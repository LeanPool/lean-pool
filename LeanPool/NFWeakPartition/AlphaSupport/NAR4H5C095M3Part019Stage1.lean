/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part018

/-! NF weak partition development: NAR4H5C095M3Part019. -/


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

theorem nb095_alphaDummy_000_ne_206 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy206 D R S_cls E) := by
  unfold nb095AlphaDummy206
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0248 D R S_cls E) 1)

theorem nb095_alphaDummy_f_ne_208 (f : Var) : f ≠ (nb095AlphaDummy208 f) := by
  unfold nb095AlphaDummy208
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0249 f) 1)

theorem nb095_alphaDummy_000_ne_205 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy205 D R S_cls E) := by
  unfold nb095AlphaDummy205
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0248 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_207 (f : Var) : f ≠ (nb095AlphaDummy207 f) := by
  unfold nb095AlphaDummy207
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0249 f) 0)

theorem nb095_alphaDummy_002_ne_253 (D R S_cls E : Class) :
    (nb095AlphaDummy002 D R S_cls E) ≠ (nb095AlphaDummy253 D R S_cls E) := by
  unfold nb095AlphaDummy253
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0256 D R S_cls E) 0)

theorem nb095_alphaDummy_x_ne_254 (x : Var) : x ≠ (nb095AlphaDummy254 x) := by
  unfold nb095AlphaDummy254
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0257 x) 0)

theorem nb095_alphaDummy_002_ne_250 (D R S_cls E : Class) :
    (nb095AlphaDummy002 D R S_cls E) ≠ (nb095AlphaDummy250 D R S_cls E) := by
  unfold nb095AlphaDummy250
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0254 D R S_cls E) 1)

theorem nb095_alphaDummy_x_ne_252 (x : Var) (R : Class) : x ≠ (nb095AlphaDummy252 x R) := by
  unfold nb095AlphaDummy252
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0255 x R) 1)

theorem nb095_alphaDummy_002_ne_249 (D R S_cls E : Class) :
    (nb095AlphaDummy002 D R S_cls E) ≠ (nb095AlphaDummy249 D R S_cls E) := by
  unfold nb095AlphaDummy249
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0254 D R S_cls E) 0)

theorem nb095_alphaDummy_x_ne_251 (x : Var) (R : Class) : x ≠ (nb095AlphaDummy251 x R) := by
  unfold nb095AlphaDummy251
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0255 x R) 0)

theorem nb095_alphaDummy_002_ne_247 (D R S_cls E : Class) :
    (nb095AlphaDummy002 D R S_cls E) ≠ (nb095AlphaDummy247 D R S_cls E) := by
  unfold nb095AlphaDummy247
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0252 D R S_cls E) 0)

theorem nb095_alphaDummy_x_ne_248 (x : Var) (D R : Class) : x ≠ (nb095AlphaDummy248 x D R) := by
  unfold nb095AlphaDummy248
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0253 x D R) 0)

theorem nb095_alphaDummy_002_ne_245 (D R S_cls E : Class) :
    (nb095AlphaDummy002 D R S_cls E) ≠ (nb095AlphaDummy245 D R S_cls E) := by
  unfold nb095AlphaDummy245
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0250 D R S_cls E) 0)

theorem nb095_alphaDummy_x_ne_246 (x : Var) (D R : Class) : x ≠ (nb095AlphaDummy246 x D R) := by
  unfold nb095AlphaDummy246
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0251 x D R) 0)

theorem nb095_alphaDummy_249_ne_256 (D R S_cls E : Class) :
    (nb095AlphaDummy249 D R S_cls E) ≠ (nb095AlphaDummy256 D R S_cls E) := by
  unfold nb095AlphaDummy256
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0286 D R S_cls E) 1)

theorem nb095_alphaDummy_251_ne_258 (x : Var) (R : Class) :
    (nb095AlphaDummy251 x R) ≠ (nb095AlphaDummy258 x R) := by
  unfold nb095AlphaDummy258
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0288 x R) 1)

theorem nb095_alphaDummy_249_ne_255 (D R S_cls E : Class) :
    (nb095AlphaDummy249 D R S_cls E) ≠ (nb095AlphaDummy255 D R S_cls E) := by
  unfold nb095AlphaDummy255
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0286 D R S_cls E) 0)

theorem nb095_alphaDummy_251_ne_257 (x : Var) (R : Class) :
    (nb095AlphaDummy251 x R) ≠ (nb095AlphaDummy257 x R) := by
  unfold nb095AlphaDummy257
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0288 x R) 0)

theorem nb095_alphaDummy_249_ne_285 (D R S_cls E : Class) :
    (nb095AlphaDummy249 D R S_cls E) ≠ (nb095AlphaDummy285 D R S_cls E) := by
  unfold nb095AlphaDummy285
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0290 D R S_cls E) 0)

theorem nb095_alphaDummy_251_ne_286 (x : Var) (R : Class) :
    (nb095AlphaDummy251 x R) ≠ (nb095AlphaDummy286 x R) := by
  unfold nb095AlphaDummy286
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0291 x R) 0)

theorem nb095_alphaDummy_249_ne_259 (D R S_cls E : Class) :
    (nb095AlphaDummy249 D R S_cls E) ≠ (nb095AlphaDummy259 D R S_cls E) := by
  unfold nb095AlphaDummy259
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0287 D R S_cls E) 0)

theorem nb095_alphaDummy_251_ne_260 (x : Var) (R : Class) :
    (nb095AlphaDummy251 x R) ≠ (nb095AlphaDummy260 x R) := by
  unfold nb095AlphaDummy260
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0289 x R) 0)

/-- Left side of the implication certified by `nb095SplitAlpha0029`. -/
@[expose]
noncomputable def nb095SplitAlpha0029Left (x u : Var) (D R S_cls : Class) (f : Var) (E : Class)
    (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) :
    TAlphaWff [((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
      ((nb095AlphaDummy000 D R S_cls E), f)] (synWfun (Class.cv (nb095AlphaDummy000 D R S_cls E)))
      (synWfun (Class.cv f)) :=
  TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.ex <|
          TAlphaWff.neg (nb095SplitAlpha0010 x u D R S_cls f E dv_f_u dv_f_x)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn _ (synCid) (nb095WppRefl0035 x u D R S_cls f E)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_012_ne_017 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_015_ne_018 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_011_ne_017 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_014_ne_018 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0011 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb095SplitAlpha0012 x u D R S_cls f E))) <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0013 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_013_ne_056 D R S_cls E)
                (nb095_alphaDummy_016_ne_058 f) <| TAlphaVar.there
                (nb095_alphaDummy_013_ne_055 D R S_cls E) (nb095_alphaDummy_016_ne_057 f) <|
              TAlphaVar.there (nb095_alphaDummy_013_ne_085 D R S_cls E)
                (nb095_alphaDummy_016_ne_086 f) <| TAlphaVar.there
                (nb095_alphaDummy_013_ne_059 D R S_cls E) (nb095_alphaDummy_016_ne_060 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (nb095SplitAlpha0014 x u D R S_cls f E)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_092_ne_095 D R S_cls E))
                (Ne.symm (nb095_alphaDummy_094_ne_096 f)) <| TAlphaVar.there
                (Ne.symm (nb095_alphaDummy_091_ne_095 D R S_cls E))
                (Ne.symm (nb095_alphaDummy_093_ne_096 f)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0015 x u D R S_cls f E))) <|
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
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0016 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0017 x u D R S_cls f E))) <|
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
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0018 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_092 D R S_cls E) (nb095_alphaDummy_f_ne_094 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_091 D R S_cls E) (nb095_alphaDummy_f_ne_093 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_095 D R S_cls E) (nb095_alphaDummy_f_ne_096 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_013 D R S_cls E) (nb095_alphaDummy_f_ne_016 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_012 D R S_cls E) (nb095_alphaDummy_f_ne_015 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_011 D R S_cls E) (nb095_alphaDummy_f_ne_014 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_017 D R S_cls E) (nb095_alphaDummy_f_ne_018 f) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0019 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_012_ne_170 D R S_cls E)
            (nb095_alphaDummy_015_ne_172 f) <| TAlphaVar.there
            (nb095_alphaDummy_012_ne_169 D R S_cls E) (nb095_alphaDummy_015_ne_171 f) <|
          TAlphaVar.there (nb095_alphaDummy_012_ne_199 D R S_cls E)
            (nb095_alphaDummy_015_ne_200 f) <| TAlphaVar.there
            (nb095_alphaDummy_012_ne_173 D R S_cls E) (nb095_alphaDummy_015_ne_174 f) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb095SplitAlpha0020 x u D R S_cls f E)) <|
  TAlphaClass.cv <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_013 D R S_cls E) (nb095_alphaDummy_f_ne_016 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_012 D R S_cls E) (nb095_alphaDummy_f_ne_015 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_011 D R S_cls E) (nb095_alphaDummy_f_ne_014 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_017 D R S_cls E) (nb095_alphaDummy_f_ne_018 f) <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)

/-- Right side of the implication certified by `nb095SplitAlpha0029`. -/
@[expose]
noncomputable def nb095SplitAlpha0029Right (x u : Var) (D R S_cls : Class) (f : Var) (E : Class)
    (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv) (dv_D_x : x ∉ D.fv) (dv_R_f : f ∉ R.fv)
    (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) (dv_u_x : u ≠ x) :
    TAlphaWff [((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
      ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.neg (Wff.classEq (synCdm (Class.cv (nb095AlphaDummy000 D R S_cls E)))
      (synCin D (synCima (synCcnv (synCdif R (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))))
      (Wff.neg (Wff.classEq (synCdm (Class.cv f)) (synCin D (synCima (synCcnv (synCdif R (synCid)))
      (synCsn (Class.cv x)))))) :=
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0022 x u D R S_cls f E)))) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_092_ne_095 D R S_cls E))
                (Ne.symm (nb095_alphaDummy_094_ne_096 f)) <| TAlphaVar.there
                (Ne.symm (nb095_alphaDummy_091_ne_095 D R S_cls E))
                (Ne.symm (nb095_alphaDummy_093_ne_096 f)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0023 x u D R S_cls f E))) <|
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
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0024 x u D R S_cls f E))) <|
      TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0025 x u D R S_cls f E))) <|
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
              TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0026 x u D R S_cls f E))) <|
      TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_092 D R S_cls E) (nb095_alphaDummy_f_ne_094 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_091 D R S_cls E) (nb095_alphaDummy_f_ne_093 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_095 D R S_cls E) (nb095_alphaDummy_f_ne_096 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_206 D R S_cls E) (nb095_alphaDummy_f_ne_208 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_205 D R S_cls E) (nb095_alphaDummy_f_ne_207 f) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn _ D (nb095FocusedRefl0002 x u D R S_cls f E dv_D_f dv_D_u dv_D_x)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_002_ne_253 D R S_cls E) (nb095_alphaDummy_x_ne_254 x) <|
      TAlphaVar.there (nb095_alphaDummy_002_ne_250 D R S_cls E) (nb095_alphaDummy_x_ne_252 x R) <|
      TAlphaVar.there (nb095_alphaDummy_002_ne_249 D R S_cls E) (nb095_alphaDummy_x_ne_251 x R) <|
      TAlphaVar.there (nb095_alphaDummy_002_ne_247 D R S_cls E) (nb095_alphaDummy_x_ne_248 x D R) <|
      TAlphaVar.there (nb095_alphaDummy_002_ne_245 D R S_cls E) (nb095_alphaDummy_x_ne_246 x D R) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) (Ne.symm dv_u_x) (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0027 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_249_ne_256 D R S_cls E)
            (nb095_alphaDummy_251_ne_258 x R) <| TAlphaVar.there
            (nb095_alphaDummy_249_ne_255 D R S_cls E) (nb095_alphaDummy_251_ne_257 x R) <|
          TAlphaVar.there (nb095_alphaDummy_249_ne_285 D R S_cls E)
            (nb095_alphaDummy_251_ne_286 x R) <| TAlphaVar.there
            (nb095_alphaDummy_249_ne_259 D R S_cls E) (nb095_alphaDummy_251_ne_260 x R) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb095SplitAlpha0028 x u D R S_cls f E)) <|
  TAlphaClass.reflOfReflOn _ (synCcnv (synCdif R (synCid)))
    (nb095WppRefl0100 x u D R S_cls f E dv_R_f dv_R_u dv_R_x)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0029`. -/
@[expose]
noncomputable def nb095SplitAlpha0029 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv)
    (dv_D_x : x ∉ D.fv) (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv)
    (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) (dv_u_x : u ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (synWfun (Class.cv (nb095AlphaDummy000 D R S_cls E))) (Wff.neg
          (Wff.classEq (synCdm (Class.cv (nb095AlphaDummy000 D R S_cls E))) (synCin D
              (synCima (synCcnv (synCdif R (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))))))
      (Wff.imp (synWfun (Class.cv f)) (Wff.neg (Wff.classEq (synCdm (Class.cv f)) (synCin D
              (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))))) :=
  TAlphaWff.imp
    (nb095SplitAlpha0029Left x u D R S_cls f E dv_f_u dv_f_x)
    (nb095SplitAlpha0029Right x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_R_f dv_R_u dv_R_x dv_f_u
      dv_f_x dv_u_x)

theorem nb095_compact_fv_empty_0222 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy293 D R S_cls E) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb095_compact_fv_empty_0223 (u : Var) (S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy294 u S_cls f E) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb095_compact_fv_empty_0224 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy291 D R S_cls E) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb095_compact_fv_empty_0225 (u : Var) (S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy292 u S_cls f E) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
