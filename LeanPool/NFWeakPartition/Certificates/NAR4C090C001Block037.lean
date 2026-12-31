/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block036

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part104`. -/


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

theorem nb090_alphaDummy_001_ne_042 (A : Class) :
    (nb090AlphaDummy001 A) ≠ (nb090AlphaDummy042 A) := by
  unfold nb090AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0642 A) 1)

theorem nb090_alphaDummy_u_ne_044 (v u h : Var) : u ≠ (nb090AlphaDummy044 v u h) := by
  unfold nb090AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0643 v u h) 1)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0082`. -/
@[expose]
noncomputable def nb090SplitAlpha0082 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_h_u : h ≠ u) (dv_u_v : u ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy297 A), (nb090AlphaDummy298 u)),
        ((nb090AlphaDummy295 A), (nb090AlphaDummy296 u)),
        ((nb090AlphaDummy283 A), (nb090AlphaDummy284 u)),
        ((nb090AlphaDummy285 A), (nb090AlphaDummy286 u)),
        ((nb090AlphaDummy288 A), (nb090AlphaDummy290 u)),
        ((nb090AlphaDummy287 A), (nb090AlphaDummy289 u)),
        ((nb090AlphaDummy042 A), (nb090AlphaDummy044 v u h)),
        ((nb090AlphaDummy041 A), (nb090AlphaDummy043 v u h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy297 A))
          (Class.cab (nb090AlphaDummy291 A)
            (synWrex (nb090AlphaDummy292 A) (Class.cv (nb090AlphaDummy001 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy291 A))
                (synCphi (Class.cv (nb090AlphaDummy292 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy297 A))
            (Class.cab (nb090AlphaDummy291 A)
              (synWrex (nb090AlphaDummy292 A) (Class.cv (nb090AlphaDummy001 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy291 A))
                  (synCphi (Class.cv (nb090AlphaDummy292 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy298 u))
          (Class.cab (nb090AlphaDummy293 u) (synWrex (nb090AlphaDummy294 u) (Class.cv u)
              (Wff.classEq (Class.cv (nb090AlphaDummy293 u))
                (synCphi (Class.cv (nb090AlphaDummy294 u))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy298 u))
            (Class.cab (nb090AlphaDummy293 u)
              (synWrex (nb090AlphaDummy294 u) (Class.cv u)
                (Wff.classEq (Class.cv (nb090AlphaDummy293 u))
                  (synCphi (Class.cv (nb090AlphaDummy294 u))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_292 A) (nb090_alphaDummy_u_ne_294 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_291 A) (nb090_alphaDummy_u_ne_293 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_297 A) (nb090_alphaDummy_u_ne_298 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_295 A) (nb090_alphaDummy_u_ne_296 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_283 A) (nb090_alphaDummy_u_ne_284 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_285 A) (nb090_alphaDummy_u_ne_286 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_288 A) (nb090_alphaDummy_u_ne_290 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_287 A) (nb090_alphaDummy_u_ne_289 u) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_042 A) (nb090_alphaDummy_u_ne_044 v u h) <|
      TAlphaVar.there (nb090_alphaDummy_001_ne_041 A) (nb090_alphaDummy_u_ne_043 v u h) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_h_u) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_u_v (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy001 A))).fv ∪ ((Class.cv (nb090AlphaDummy283
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv u)).fv ∪ ((Class.cv (nb090AlphaDummy284 u))).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_292_ne_299 A) (nb090_alphaDummy_294_ne_301 u) <|
      TAlphaVar.there (nb090_alphaDummy_292_ne_300 A) (nb090_alphaDummy_294_ne_302 u) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy292 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy294 u))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_299_ne_306 A) (nb090_alphaDummy_301_ne_309 u) <|
              TAlphaVar.there (nb090_alphaDummy_299_ne_305 A) (nb090_alphaDummy_301_ne_308 u) <|
              TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_306_ne_313 A)
                        (nb090_alphaDummy_309_ne_314 u) <| TAlphaVar.there
                        (nb090_alphaDummy_306_ne_311 A) (nb090_alphaDummy_309_ne_312 u) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_307_ne_313 A) (nb090_alphaDummy_310_ne_314 u) <|
                  TAlphaVar.there (nb090_alphaDummy_307_ne_311 A) (nb090_alphaDummy_310_ne_312 u) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_306_ne_317 A) (nb090_alphaDummy_309_ne_318 u) <|
              TAlphaVar.there (nb090_alphaDummy_306_ne_315 A) (nb090_alphaDummy_309_ne_316 u) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_307_ne_319 A) (nb090_alphaDummy_310_ne_320 u) <|
          TAlphaVar.there (nb090_alphaDummy_307_ne_315 A) (nb090_alphaDummy_310_ne_316 u) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part105`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0083`. -/
@[expose]
noncomputable def nb090SplitAlpha0083 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy325 A), (nb090AlphaDummy326 u)),
        ((nb090AlphaDummy323 A), (nb090AlphaDummy324 u)),
        ((nb090AlphaDummy292 A), (nb090AlphaDummy294 u)),
        ((nb090AlphaDummy291 A), (nb090AlphaDummy293 u)),
        ((nb090AlphaDummy321 A), (nb090AlphaDummy322 u)),
        ((nb090AlphaDummy295 A), (nb090AlphaDummy296 u)),
        ((nb090AlphaDummy283 A), (nb090AlphaDummy284 u)),
        ((nb090AlphaDummy285 A), (nb090AlphaDummy286 u)),
        ((nb090AlphaDummy288 A), (nb090AlphaDummy290 u)),
        ((nb090AlphaDummy287 A), (nb090AlphaDummy289 u)),
        ((nb090AlphaDummy042 A), (nb090AlphaDummy044 v u h)),
        ((nb090AlphaDummy041 A), (nb090AlphaDummy043 v u h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy325 A))
          (synCphi (Class.cv (nb090AlphaDummy292 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy325 A))
            (synCphi (Class.cv (nb090AlphaDummy292 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy326 u))
          (synCphi (Class.cv (nb090AlphaDummy294 u)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy326 u))
            (synCphi (Class.cv (nb090AlphaDummy294 u)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_292_ne_299 A) (nb090_alphaDummy_294_ne_301 u) <|
      TAlphaVar.there (nb090_alphaDummy_292_ne_300 A) (nb090_alphaDummy_294_ne_302 u) <|
      TAlphaVar.there (nb090_alphaDummy_292_ne_325 A) (nb090_alphaDummy_294_ne_326 u) <|
      TAlphaVar.there (nb090_alphaDummy_292_ne_323 A) (nb090_alphaDummy_294_ne_324 u) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy292 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy294 u))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_299_ne_306 A) (nb090_alphaDummy_301_ne_309 u) <|
              TAlphaVar.there (nb090_alphaDummy_299_ne_305 A) (nb090_alphaDummy_301_ne_308 u) <|
              TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_306_ne_313 A)
                        (nb090_alphaDummy_309_ne_314 u) <| TAlphaVar.there
                        (nb090_alphaDummy_306_ne_311 A) (nb090_alphaDummy_309_ne_312 u) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_307_ne_313 A) (nb090_alphaDummy_310_ne_314 u) <|
                  TAlphaVar.there (nb090_alphaDummy_307_ne_311 A) (nb090_alphaDummy_310_ne_312 u) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_306_ne_317 A) (nb090_alphaDummy_309_ne_318 u) <|
              TAlphaVar.there (nb090_alphaDummy_306_ne_315 A) (nb090_alphaDummy_309_ne_316 u) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy299 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy301 u))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_307_ne_319 A) (nb090_alphaDummy_310_ne_320 u) <|
          TAlphaVar.there (nb090_alphaDummy_307_ne_315 A) (nb090_alphaDummy_310_ne_316 u) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_299_ne_303 A) (nb090_alphaDummy_301_ne_304 u) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb090_wpp_notmem_1606 (A : Class) : (nb090AlphaDummy042 A) ∉ ((synC2nd)).fv :=
  by simpa only [nb090AlphaDummy042, fv_syn_c2nd] using (nb090_compact_fv_empty_0464 A)

theorem nb090_wpp_notmem_1607 (v : Var) (u : Var) (h : Var) :
    (nb090AlphaDummy044 v u h) ∉ ((synC2nd)).fv := by
  simpa only [nb090AlphaDummy044, fv_syn_c2nd] using
    (nb090_compact_fv_empty_0465 v u h)

theorem nb090_compact_envfresh_0283 (v : Var) (u : Var) (A : Class) (h : Var) :
    TEnvFresh
      [((nb090AlphaDummy283 A), (nb090AlphaDummy284 u)),
        ((nb090AlphaDummy285 A), (nb090AlphaDummy286 u)),
        ((nb090AlphaDummy288 A), (nb090AlphaDummy290 u)),
        ((nb090AlphaDummy287 A), (nb090AlphaDummy289 u)),
        ((nb090AlphaDummy042 A), (nb090AlphaDummy044 v u h)),
        ((nb090AlphaDummy041 A), (nb090AlphaDummy043 v u h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synC2nd)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb090AlphaDummy283 A) (nb090AlphaDummy284 u)
      (nb090_wpp_notmem_0838 A) (nb090_wpp_notmem_0839 u)
      (TEnvFresh.consFresh (nb090AlphaDummy285 A) (nb090AlphaDummy286 u)
        (nb090_wpp_notmem_0840 A) (nb090_wpp_notmem_0841 u)
        (TEnvFresh.consFresh (nb090AlphaDummy288 A) (nb090AlphaDummy290 u)
          (nb090_wpp_notmem_0842 A) (nb090_wpp_notmem_0843 u)
          (TEnvFresh.consFresh (nb090AlphaDummy287 A) (nb090AlphaDummy289 u)
            (nb090_wpp_notmem_0844 A) (nb090_wpp_notmem_0845 u)
            (TEnvFresh.consFresh (nb090AlphaDummy042 A) (nb090AlphaDummy044 v u h)
              (nb090_wpp_notmem_1606 A) (nb090_wpp_notmem_1607 v u h)
              (TEnvFresh.consFresh (nb090AlphaDummy041 A) (nb090AlphaDummy043 v u h)
                (nb090_wpp_notmem_1596 A) (nb090_wpp_notmem_1597 v u h)
                (TEnvFresh.consFresh (nb090AlphaDummy000 A) h (nb090_wpp_notmem_0846 A)
                  (nb090_wpp_notmem_0847 h) (TEnvFresh.consFresh (nb090AlphaDummy002 A) v
                    (nb090_wpp_notmem_0848 A) (nb090_wpp_notmem_0849 v)
                    (TEnvFresh.consFresh (nb090AlphaDummy001 A) u
                      (nb090_wpp_notmem_0850 A) (nb090_wpp_notmem_0851 u)
                      (TEnvFresh.consFresh (nb090AlphaDummy003 A)
                        (nb090AlphaDummy004 v u A h) (nb090_wpp_notmem_0852 A)
                        (nb090_wpp_notmem_0853 v u A h)
                        (TEnvFresh.nil ((synC2nd)).fv)))))))))))

/-- Checked nominal proof certificate identified upstream as `nb090_wpp_refl_0283`. -/
@[expose]
noncomputable def nb090WppRefl0283 (v : Var) (u : Var) (A : Class) (h : Var) :
    TReflOn
      [((nb090AlphaDummy283 A), (nb090AlphaDummy284 u)),
        ((nb090AlphaDummy285 A), (nb090AlphaDummy286 u)),
        ((nb090AlphaDummy288 A), (nb090AlphaDummy290 u)),
        ((nb090AlphaDummy287 A), (nb090AlphaDummy289 u)),
        ((nb090AlphaDummy042 A), (nb090AlphaDummy044 v u h)),
        ((nb090AlphaDummy041 A), (nb090AlphaDummy043 v u h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synC2nd)).fv :=
  TEnvFresh.reflOn (nb090_compact_envfresh_0283 v u A h)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
