/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4H5C095M3Part035Stage1


/-! NF weak partition development: NAR4H5C095M3Part035. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_wpp_refl_0259`. -/
@[expose]
noncomputable def nb095WppRefl0259 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_S_f : f ∉ S_cls.fv) (dv_S_u : u ∉ S_cls.fv)
    (dv_S_x : x ∉ S_cls.fv) :
    TReflOn
      [((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)),
        ((nb095AlphaDummy339 D R S_cls E), (nb095AlphaDummy341 u S_cls)),
        ((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)),
        ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u S_cls E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      ((synCcnv (synCdif S_cls (synCid)))).fv :=
  TEnvFresh.reflOn (nb095_compact_envfresh_0264 x u D R S_cls f E dv_S_f dv_S_u dv_S_x)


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

/-- Left side of the implication certified by `nb095SplitAlpha0078`. -/
@[expose]
noncomputable def nb095SplitAlpha0078Left (x u : Var) (D R S_cls : Class) (f : Var) (E : Class)
    (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv) (dv_D_x : x ∉ D.fv) (dv_E_f : f ∉ E.fv)
    (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv) (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv)
    (dv_R_x : x ∉ R.fv) (dv_S_f : f ∉ S_cls.fv) (dv_S_u : u ∉ S_cls.fv) (dv_S_x : x ∉ S_cls.fv)
    (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) (dv_u_x : u ≠ x) :
    TAlphaWff [((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
      ((nb095AlphaDummy000 D R S_cls E), f)] (synWf1 (Class.cv (nb095AlphaDummy000 D R S_cls E))
      (synCin D (synCima (synCcnv (synCdif R (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))
      (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))) (synWf1 (Class.cv f)
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
      (synCin E (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))) :=
  TAlphaWff.conj
    (TAlphaWff.conj
        (TAlphaWff.neg
            (nb095SplitAlpha0029 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_R_f dv_R_u dv_R_x dv_f_u
                dv_f_x dv_u_x)) <| TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.neg
            (nb095SplitAlpha0034 x u D R S_cls f E dv_E_f dv_E_u dv_E_x dv_S_f dv_S_u dv_S_x dv_f_u
                dv_f_x)) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0036 x u D R S_cls f E)))) <|
      TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_296 D R S_cls E) (nb095_alphaDummy_f_ne_298 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_295 D R S_cls E) (nb095_alphaDummy_f_ne_297 f) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.ex <|
          TAlphaWff.neg (nb095SplitAlpha0056 x u D R S_cls f E dv_f_u dv_f_x)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn _ (synCid) (nb095WppRefl0188 x u D R S_cls f E)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_386_ne_391 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_389_ne_392 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_385_ne_391 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_388_ne_392 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0057 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb095SplitAlpha0058 x u D R S_cls f E))) <| TAlphaWff.ex <|
  TAlphaWff.conj (nb095SplitAlpha0069 x u D R S_cls f E dv_f_u dv_f_x) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0070 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_386_ne_544 D R S_cls E)
            (nb095_alphaDummy_389_ne_546 f) <| TAlphaVar.there
            (nb095_alphaDummy_386_ne_543 D R S_cls E) (nb095_alphaDummy_389_ne_545 f) <|
          TAlphaVar.there (nb095_alphaDummy_386_ne_573 D R S_cls E)
            (nb095_alphaDummy_389_ne_574 f) <| TAlphaVar.there
            (nb095_alphaDummy_386_ne_547 D R S_cls E) (nb095_alphaDummy_389_ne_548 f) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb095SplitAlpha0071 x u D R S_cls f E)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_092_ne_095 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_094_ne_096 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_091_ne_095 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_093_ne_096 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0072 x u D R S_cls f E))) <|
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
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0073 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0074 x u D R S_cls f E))) <|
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
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0075 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_092 D R S_cls E) (nb095_alphaDummy_f_ne_094 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_091 D R S_cls E) (nb095_alphaDummy_f_ne_093 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_095 D R S_cls E) (nb095_alphaDummy_f_ne_096 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_387 D R S_cls E) (nb095_alphaDummy_f_ne_390 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_386 D R S_cls E) (nb095_alphaDummy_f_ne_389 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_385 D R S_cls E) (nb095_alphaDummy_f_ne_388 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_391 D R S_cls E) (nb095_alphaDummy_f_ne_392 f) <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)

/-- Right side of the implication certified by `nb095SplitAlpha0078`. -/
@[expose]
noncomputable def nb095SplitAlpha0078Right (x u : Var) (D R S_cls : Class) (f : Var) (E : Class)
    (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv) (dv_D_x : x ∉ D.fv) (dv_E_f : f ∉ E.fv)
    (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv) (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv)
    (dv_R_x : x ∉ R.fv) (dv_S_f : f ∉ S_cls.fv) (dv_S_u : u ∉ S_cls.fv) (dv_S_x : x ∉ S_cls.fv)
    (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) (dv_u_x : u ≠ x) :
    TAlphaWff [((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
      ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.neg (synWfo (Class.cv (nb095AlphaDummy000 D R S_cls E))
      (synCin D (synCima (synCcnv (synCdif R (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))
      (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
      (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))))) (Wff.neg (synWfo (Class.cv f)
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
      (synCin E (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.neg
        (nb095SplitAlpha0029 x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_R_f dv_R_u dv_R_x dv_f_u
            dv_f_x dv_u_x)) <| TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0036 x u D R S_cls f E)))) <|
      TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_296 D R S_cls E) (nb095_alphaDummy_f_ne_298 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_295 D R S_cls E) (nb095_alphaDummy_f_ne_297 f) <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
      TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn _ E (nb095FocusedRefl0004 x u D R S_cls f E dv_E_f dv_E_u dv_E_x)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_001_ne_343 D R S_cls E) (nb095_alphaDummy_u_ne_344 u) <|
      TAlphaVar.there (nb095_alphaDummy_001_ne_340 D R S_cls E)
        (nb095_alphaDummy_u_ne_342 u S_cls) <| TAlphaVar.there
        (nb095_alphaDummy_001_ne_339 D R S_cls E) (nb095_alphaDummy_u_ne_341 u S_cls) <|
      TAlphaVar.there (nb095_alphaDummy_001_ne_337 D R S_cls E)
        (nb095_alphaDummy_u_ne_338 u S_cls E) <| TAlphaVar.there
        (nb095_alphaDummy_001_ne_335 D R S_cls E) (nb095_alphaDummy_u_ne_336 u S_cls E) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0076 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_339_ne_346 D R S_cls E)
            (nb095_alphaDummy_341_ne_348 u S_cls) <| TAlphaVar.there
            (nb095_alphaDummy_339_ne_345 D R S_cls E) (nb095_alphaDummy_341_ne_347 u S_cls) <|
          TAlphaVar.there (nb095_alphaDummy_339_ne_375 D R S_cls E)
            (nb095_alphaDummy_341_ne_376 u S_cls) <| TAlphaVar.there
            (nb095_alphaDummy_339_ne_349 D R S_cls E) (nb095_alphaDummy_341_ne_350 u S_cls) <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb095SplitAlpha0077 x u D R S_cls f E)) <|
  TAlphaClass.reflOfReflOn _ (synCcnv (synCdif S_cls (synCid)))
    (nb095WppRefl0259 x u D R S_cls f E dv_S_f dv_S_u dv_S_x)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0078`. -/
@[expose]
noncomputable def nb095SplitAlpha0078 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv)
    (dv_D_x : x ∉ D.fv) (dv_E_f : f ∉ E.fv) (dv_E_u : u ∉ E.fv) (dv_E_x : x ∉ E.fv)
    (dv_R_f : f ∉ R.fv) (dv_R_u : u ∉ R.fv) (dv_R_x : x ∉ R.fv) (dv_S_f : f ∉ S_cls.fv)
    (dv_S_u : u ∉ S_cls.fv) (dv_S_x : x ∉ S_cls.fv) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x)
    (dv_u_x : u ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy001 D R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (synWf1 (Class.cv (nb095AlphaDummy000 D R S_cls E)) (synCin D
            (synCima (synCcnv (synCdif R (synCid)))
              (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synCin E
            (synCima (synCcnv (synCdif S_cls (synCid)))
              (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))) (Wff.neg
          (synWfo (Class.cv (nb095AlphaDummy000 D R S_cls E)) (synCin D
              (synCima (synCcnv (synCdif R (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synCin E
              (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))))))
      (Wff.imp (synWf1 (Class.cv f)
          (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
          (synCin E (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))))
        (Wff.neg (synWfo (Class.cv f) (synCin D
              (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x)))) (synCin E
              (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))))) :=
  TAlphaWff.imp
    (nb095SplitAlpha0078Left x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_E_f dv_E_u dv_E_x dv_R_f
      dv_R_u dv_R_x dv_S_f dv_S_u dv_S_x dv_f_u dv_f_x dv_u_x)
    (nb095SplitAlpha0078Right x u D R S_cls f E dv_D_f dv_D_u dv_D_x dv_E_f dv_E_u dv_E_x dv_R_f
      dv_R_u dv_R_x dv_S_f dv_S_u dv_S_x dv_f_u dv_f_x dv_u_x)

theorem nb095_focused_notmem_0044 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy003 D R S_cls E) ∉ D.fv :=
  by
  change
    freshVar
        (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv ∪ ((synCin R (synCxp (synCin D
                        (synCima (synCcnv (synCdif R (synCid)))
                          (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synCin D
                        (synCima (synCcnv (synCdif R (synCid))) (synCsn
                            (Class.cv (nb095AlphaDummy002 D R S_cls E)))))))).fv ∪
              ((synCin S_cls (synCxp (synCin E
                      (synCima (synCcnv (synCdif S_cls (synCid)))
                        (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))) (synCin E
                      (synCima (synCcnv (synCdif S_cls (synCid)))
                        (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))))).fv ∪
            ((synCin D (synCima (synCcnv (synCdif R (synCid)))
                  (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))).fv ∪ ((synCin E
              (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))).fv)
        0 ∉
      D.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  right
  rw [fv_syn_cin R
      (synCxp (synCin D (synCima (synCcnv (synCdif R (synCid)))
            (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))) (synCin D
          (synCima (synCcnv (synCdif R (synCid)))
            (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cxp
      (synCin D (synCima (synCcnv (synCdif R (synCid)))
          (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))
      (synCin D (synCima (synCcnv (synCdif R (synCid)))
          (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E)))))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_cin D
      (synCima (synCcnv (synCdif R (synCid)))
        (synCsn (Class.cv (nb095AlphaDummy002 D R S_cls E))))]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_focused_notmem_0045 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    (nb095AlphaDummy005 x u D R S_cls f E) ∉ D.fv :=
  by
  change
    freshVar
        (((Class.cv f)).fv ∪ ((synCin R (synCxp (synCin D
                        (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
                      (synCin D (synCima (synCcnv (synCdif R (synCid)))
                          (synCsn (Class.cv x))))))).fv ∪ ((synCin S_cls (synCxp (synCin E
                      (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))
                    (synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                        (synCsn (Class.cv u))))))).fv ∪ ((synCin D
                (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))).fv ∪
          ((synCin E (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv u))))).fv)
        0 ∉
      D.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  right
  rw [fv_syn_cin R
      (synCxp (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
        (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x)))))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cxp
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))
      (synCin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x))))]
  rw [Finset.mem_union]
  left
  rw [fv_syn_cin D (synCima (synCcnv (synCdif R (synCid))) (synCsn (Class.cv x)))]
  rw [Finset.mem_union]
  left
  exact hu

theorem nb095_compact_envfresh_0265 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_D_f : f ∉ D.fv) (dv_D_u : u ∉ D.fv)
    (dv_D_x : x ∉ D.fv) :
    TEnvFresh
      [((nb095AlphaDummy247 D R S_cls E), (nb095AlphaDummy248 x D R)),
        ((nb095AlphaDummy245 D R S_cls E), (nb095AlphaDummy246 x D R)),
        ((nb095AlphaDummy003 D R S_cls E), (nb095AlphaDummy005 x u D R S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      D.fv :=
  by
  exact
    (TEnvFresh.consFresh (nb095AlphaDummy247 D R S_cls E) (nb095AlphaDummy248 x D R)
      (nb095_focused_notmem_0005 D R S_cls E) (nb095_focused_notmem_0006 x D R)
      (TEnvFresh.consFresh (nb095AlphaDummy245 D R S_cls E)
        (nb095AlphaDummy246 x D R) (nb095_focused_notmem_0007 D R S_cls E)
        (nb095_focused_notmem_0008 x D R)
        (TEnvFresh.consFresh (nb095AlphaDummy003 D R S_cls E)
          (nb095AlphaDummy005 x u D R S_cls f E) (nb095_focused_notmem_0044 D R S_cls E)
          (nb095_focused_notmem_0045 x u D R S_cls f E)
          (TEnvFresh.consFresh (nb095AlphaDummy001 D R S_cls E) u
            (nb095_focused_notmem_0009 D R S_cls E) dv_D_u
            (TEnvFresh.consFresh (nb095AlphaDummy002 D R S_cls E) x
              (nb095_focused_notmem_0000 D R S_cls E) dv_D_x
              (TEnvFresh.consFresh (nb095AlphaDummy000 D R S_cls E) f
                (nb095_focused_notmem_0001 D R S_cls E) dv_D_f (TEnvFresh.nil D.fv)))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
