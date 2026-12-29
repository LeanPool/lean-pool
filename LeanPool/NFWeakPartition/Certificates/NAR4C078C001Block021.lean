/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.AlphaSupport.NAR4C078C001Part070Stage1

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part070`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_wpp_refl_0136`. -/
@[expose]
noncomputable def nb078WppRefl0136 (x : Var) (y : Var) (g : Var) :
    TReflOn
      [((nb078AlphaDummy285), (nb078AlphaDummy286 g)),
        ((nb078AlphaDummy283), (nb078AlphaDummy284 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      ((synCid)).fv :=
  TEnvFresh.reflOn (nb078_compact_envfresh_0136 x y g)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0041`. -/
@[expose]
noncomputable def nb078SplitAlpha0041 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy301), (nb078AlphaDummy302 g)),
        ((nb078AlphaDummy299), (nb078AlphaDummy300 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy301))
          (Class.cab (nb078AlphaDummy295)
            (synWrex (nb078AlphaDummy296) (Class.cv (nb078AlphaDummy287))
              (Wff.classEq (Class.cv (nb078AlphaDummy295))
                (synCphi (Class.cv (nb078AlphaDummy296))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy301)) (Class.cab (nb078AlphaDummy295)
              (synWrex (nb078AlphaDummy296) (Class.cv (nb078AlphaDummy287))
                (Wff.classEq (Class.cv (nb078AlphaDummy295))
                  (synCphi (Class.cv (nb078AlphaDummy296)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy302 g))
          (Class.cab (nb078AlphaDummy297 g)
            (synWrex (nb078AlphaDummy298 g) (Class.cv (nb078AlphaDummy290 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy297 g))
                (synCphi (Class.cv (nb078AlphaDummy298 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy302 g))
            (Class.cab (nb078AlphaDummy297 g)
              (synWrex (nb078AlphaDummy298 g) (Class.cv (nb078AlphaDummy290 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy297 g))
                  (synCphi (Class.cv (nb078AlphaDummy298 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_287_ne_296 (nb078_alphaDummy_290_ne_298 g) <|
      TAlphaVar.there nb078_alphaDummy_287_ne_295 (nb078_alphaDummy_290_ne_297 g) <|
      TAlphaVar.there nb078_alphaDummy_287_ne_301 (nb078_alphaDummy_290_ne_302 g) <|
      TAlphaVar.there nb078_alphaDummy_287_ne_299 (nb078_alphaDummy_290_ne_300 g) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy001)))).fv) (by decide))
        (freshVar_injective (((Class.cv g)).fv ∪ ((synCcnv (Class.cv g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy287))).fv ∪ ((Class.cv
            (nb078AlphaDummy288))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy290 g))).fv ∪ ((Class.cv (nb078AlphaDummy291
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_296_ne_303 (nb078_alphaDummy_298_ne_305 g) <|
      TAlphaVar.there nb078_alphaDummy_296_ne_304 (nb078_alphaDummy_298_ne_306 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy296))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy298 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_303_ne_310 (nb078_alphaDummy_305_ne_313 g) <|
              TAlphaVar.there nb078_alphaDummy_303_ne_309 (nb078_alphaDummy_305_ne_312 g) <|
              TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_310_ne_317 (nb078_alphaDummy_313_ne_318 g) <|
                      TAlphaVar.there nb078_alphaDummy_310_ne_315 (nb078_alphaDummy_313_ne_316 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_311_ne_317 (nb078_alphaDummy_314_ne_318 g) <|
                  TAlphaVar.there nb078_alphaDummy_311_ne_315 (nb078_alphaDummy_314_ne_316 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_310_ne_321 (nb078_alphaDummy_313_ne_322 g) <|
              TAlphaVar.there nb078_alphaDummy_310_ne_319 (nb078_alphaDummy_313_ne_320 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_311_ne_323 (nb078_alphaDummy_314_ne_324 g) <|
          TAlphaVar.there nb078_alphaDummy_311_ne_319 (nb078_alphaDummy_314_ne_320 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part071`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0042`. -/
@[expose]
noncomputable def nb078SplitAlpha0042 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy296), (nb078AlphaDummy298 g)),
        ((nb078AlphaDummy295), (nb078AlphaDummy297 g)),
        ((nb078AlphaDummy325), (nb078AlphaDummy326 g)),
        ((nb078AlphaDummy299), (nb078AlphaDummy300 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy296))
          (Class.cv (nb078AlphaDummy288))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy295))
            (synCun (synCphi (Class.cv (nb078AlphaDummy296))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy298 g))
          (Class.cv (nb078AlphaDummy291 g))) (Wff.neg
          (Wff.classEq (Class.cv (nb078AlphaDummy297 g))
            (synCun (synCphi (Class.cv (nb078AlphaDummy298 g))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_288_ne_296 (nb078_alphaDummy_291_ne_298 g) <|
      TAlphaVar.there nb078_alphaDummy_288_ne_295 (nb078_alphaDummy_291_ne_297 g) <|
      TAlphaVar.there nb078_alphaDummy_288_ne_325 (nb078_alphaDummy_291_ne_326 g) <|
      TAlphaVar.there nb078_alphaDummy_288_ne_299 (nb078_alphaDummy_291_ne_300 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy287))).fv ∪ ((Class.cv
            (nb078AlphaDummy288))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy290 g))).fv ∪ ((Class.cv (nb078AlphaDummy291
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_296_ne_303 (nb078_alphaDummy_298_ne_305 g) <|
          TAlphaVar.there nb078_alphaDummy_296_ne_304 (nb078_alphaDummy_298_ne_306 g) <|
          TAlphaVar.there nb078_alphaDummy_296_ne_329 (nb078_alphaDummy_298_ne_330 g) <|
          TAlphaVar.there nb078_alphaDummy_296_ne_327 (nb078_alphaDummy_298_ne_328 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy296))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy298 g))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_303_ne_310 (nb078_alphaDummy_305_ne_313 g) <|
                  TAlphaVar.there nb078_alphaDummy_303_ne_309 (nb078_alphaDummy_305_ne_312 g) <|
                  TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_310_ne_317
                            (nb078_alphaDummy_313_ne_318 g) <| TAlphaVar.there
                            nb078_alphaDummy_310_ne_315 (nb078_alphaDummy_313_ne_316 g) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_311_ne_317 (nb078_alphaDummy_314_ne_318 g) <|
                      TAlphaVar.there nb078_alphaDummy_311_ne_315 (nb078_alphaDummy_314_ne_316 g) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_310_ne_321 (nb078_alphaDummy_313_ne_322 g) <|
                  TAlphaVar.there nb078_alphaDummy_310_ne_319 (nb078_alphaDummy_313_ne_320 g) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy303))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy305 g))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_311_ne_323 (nb078_alphaDummy_314_ne_324 g) <|
              TAlphaVar.there nb078_alphaDummy_311_ne_319 (nb078_alphaDummy_314_ne_320 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_303_ne_307 (nb078_alphaDummy_305_ne_308 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part072`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0043`. -/
@[expose]
noncomputable def nb078SplitAlpha0043 (x : Var) (y : Var) (g : Var) :
    TAlphaWff
      [((nb078AlphaDummy337), (nb078AlphaDummy338 g)),
        ((nb078AlphaDummy335), (nb078AlphaDummy336 g)),
        ((nb078AlphaDummy289), (nb078AlphaDummy292 g)),
        ((nb078AlphaDummy288), (nb078AlphaDummy291 g)),
        ((nb078AlphaDummy287), (nb078AlphaDummy290 g)),
        ((nb078AlphaDummy293), (nb078AlphaDummy294 g)),
        ((nb078AlphaDummy001), g), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy337))
          (Class.cab (nb078AlphaDummy331)
            (synWrex (nb078AlphaDummy332) (Class.cv (nb078AlphaDummy287))
              (Wff.classEq (Class.cv (nb078AlphaDummy331))
                (synCphi (Class.cv (nb078AlphaDummy332))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy337)) (Class.cab (nb078AlphaDummy331)
              (synWrex (nb078AlphaDummy332) (Class.cv (nb078AlphaDummy287))
                (Wff.classEq (Class.cv (nb078AlphaDummy331))
                  (synCphi (Class.cv (nb078AlphaDummy332)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy338 g))
          (Class.cab (nb078AlphaDummy333 g)
            (synWrex (nb078AlphaDummy334 g) (Class.cv (nb078AlphaDummy290 g))
              (Wff.classEq (Class.cv (nb078AlphaDummy333 g))
                (synCphi (Class.cv (nb078AlphaDummy334 g))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy338 g))
            (Class.cab (nb078AlphaDummy333 g)
              (synWrex (nb078AlphaDummy334 g) (Class.cv (nb078AlphaDummy290 g))
                (Wff.classEq (Class.cv (nb078AlphaDummy333 g))
                  (synCphi (Class.cv (nb078AlphaDummy334 g))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_287_ne_332 (nb078_alphaDummy_290_ne_334 g) <|
      TAlphaVar.there nb078_alphaDummy_287_ne_331 (nb078_alphaDummy_290_ne_333 g) <|
      TAlphaVar.there nb078_alphaDummy_287_ne_337 (nb078_alphaDummy_290_ne_338 g) <|
      TAlphaVar.there nb078_alphaDummy_287_ne_335 (nb078_alphaDummy_290_ne_336 g) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy001)))).fv) (by decide))
        (freshVar_injective (((Class.cv g)).fv ∪ ((synCcnv (Class.cv g))).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy001))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy001)))).fv) (by decide))
        (freshVar_injective (((Class.cv g)).fv ∪ ((synCcnv (Class.cv g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy287))).fv ∪ ((Class.cv
            (nb078AlphaDummy289))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy290 g))).fv ∪ ((Class.cv (nb078AlphaDummy292
            g))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_332_ne_339 (nb078_alphaDummy_334_ne_341 g) <|
      TAlphaVar.there nb078_alphaDummy_332_ne_340 (nb078_alphaDummy_334_ne_342 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy332))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy334 g))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_339_ne_346 (nb078_alphaDummy_341_ne_349 g) <|
              TAlphaVar.there nb078_alphaDummy_339_ne_345 (nb078_alphaDummy_341_ne_348 g) <|
              TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_346_ne_353 (nb078_alphaDummy_349_ne_354 g) <|
                      TAlphaVar.there nb078_alphaDummy_346_ne_351 (nb078_alphaDummy_349_ne_352 g) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_347_ne_353 (nb078_alphaDummy_350_ne_354 g) <|
                  TAlphaVar.there nb078_alphaDummy_347_ne_351 (nb078_alphaDummy_350_ne_352 g) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_346_ne_357 (nb078_alphaDummy_349_ne_358 g) <|
              TAlphaVar.there nb078_alphaDummy_346_ne_355 (nb078_alphaDummy_349_ne_356 g) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy339))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy341 g))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_347_ne_359 (nb078_alphaDummy_350_ne_360 g) <|
          TAlphaVar.there nb078_alphaDummy_347_ne_355 (nb078_alphaDummy_350_ne_356 g) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_339_ne_343 (nb078_alphaDummy_341_ne_344 g) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
