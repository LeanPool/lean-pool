/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block019

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part058`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0035`. -/
@[expose]
noncomputable def nb090SplitAlpha0035 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy341 A), (nb090AlphaDummy342 h)),
        ((nb090AlphaDummy334 A), (nb090AlphaDummy336 h)),
        ((nb090AlphaDummy333 A), (nb090AlphaDummy335 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classMem (Class.cv (nb090AlphaDummy341 A)) (synCcompl
          (Class.cab (nb090AlphaDummy337 A)
            (synWrex (nb090AlphaDummy338 A) (Class.cv (nb090AlphaDummy334 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy337 A))
                (synCphi (Class.cv (nb090AlphaDummy338 A))))))))
      (Wff.classMem (Class.cv (nb090AlphaDummy342 h)) (synCcompl
          (Class.cab (nb090AlphaDummy339 h)
            (synWrex (nb090AlphaDummy340 h) (Class.cv (nb090AlphaDummy336 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy339 h))
                (synCphi (Class.cv (nb090AlphaDummy340 h)))))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_334_ne_338 A) (nb090_alphaDummy_336_ne_340 h) <|
      TAlphaVar.there (nb090_alphaDummy_334_ne_337 A) (nb090_alphaDummy_336_ne_339 h) <|
      TAlphaVar.there (nb090_alphaDummy_334_ne_343 A) (nb090_alphaDummy_336_ne_344 h) <|
      TAlphaVar.there (nb090_alphaDummy_334_ne_341 A) (nb090_alphaDummy_336_ne_342 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy334 A))).fv ∪ ((Class.cv (nb090AlphaDummy333
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy336 h))).fv ∪ ((Class.cv (nb090AlphaDummy335
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_338_ne_345 A) (nb090_alphaDummy_340_ne_347 h) <|
      TAlphaVar.there (nb090_alphaDummy_338_ne_346 A) (nb090_alphaDummy_340_ne_348 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy338 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy340 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_345_ne_352 A) (nb090_alphaDummy_347_ne_355 h) <|
              TAlphaVar.there (nb090_alphaDummy_345_ne_351 A) (nb090_alphaDummy_347_ne_354 h) <|
              TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_352_ne_359 A)
                        (nb090_alphaDummy_355_ne_360 h) <| TAlphaVar.there
                        (nb090_alphaDummy_352_ne_357 A) (nb090_alphaDummy_355_ne_358 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_353_ne_359 A) (nb090_alphaDummy_356_ne_360 h) <|
                  TAlphaVar.there (nb090_alphaDummy_353_ne_357 A) (nb090_alphaDummy_356_ne_358 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_352_ne_363 A) (nb090_alphaDummy_355_ne_364 h) <|
              TAlphaVar.there (nb090_alphaDummy_352_ne_361 A) (nb090_alphaDummy_355_ne_362 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_353_ne_365 A) (nb090_alphaDummy_356_ne_366 h) <|
          TAlphaVar.there (nb090_alphaDummy_353_ne_361 A) (nb090_alphaDummy_356_ne_362 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part059`. -/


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

theorem nb090_alphaDummy_333_ne_338 (A : Class) :
    (nb090AlphaDummy333 A) ≠ (nb090AlphaDummy338 A) := by
  unfold nb090AlphaDummy338
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0366 A) 1)

theorem nb090_alphaDummy_335_ne_340 (h : Var) :
    (nb090AlphaDummy335 h) ≠ (nb090AlphaDummy340 h) := by
  unfold nb090AlphaDummy340
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0368 h) 1)

theorem nb090_alphaDummy_333_ne_337 (A : Class) :
    (nb090AlphaDummy333 A) ≠ (nb090AlphaDummy337 A) := by
  unfold nb090AlphaDummy337
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0366 A) 0)

theorem nb090_alphaDummy_335_ne_339 (h : Var) :
    (nb090AlphaDummy335 h) ≠ (nb090AlphaDummy339 h) := by
  unfold nb090AlphaDummy339
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0368 h) 0)

theorem nb090_alphaDummy_333_ne_367 (A : Class) :
    (nb090AlphaDummy333 A) ≠ (nb090AlphaDummy367 A) := by
  unfold nb090AlphaDummy367
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0370 A) 0)

theorem nb090_alphaDummy_335_ne_368 (h : Var) :
    (nb090AlphaDummy335 h) ≠ (nb090AlphaDummy368 h) := by
  unfold nb090AlphaDummy368
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0371 h) 0)

theorem nb090_alphaDummy_333_ne_341 (A : Class) :
    (nb090AlphaDummy333 A) ≠ (nb090AlphaDummy341 A) := by
  unfold nb090AlphaDummy341
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0367 A) 0)

theorem nb090_alphaDummy_335_ne_342 (h : Var) :
    (nb090AlphaDummy335 h) ≠ (nb090AlphaDummy342 h) := by
  unfold nb090AlphaDummy342
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0369 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0036`. -/
@[expose]
noncomputable def nb090SplitAlpha0036 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy338 A), (nb090AlphaDummy340 h)),
        ((nb090AlphaDummy337 A), (nb090AlphaDummy339 h)),
        ((nb090AlphaDummy367 A), (nb090AlphaDummy368 h)),
        ((nb090AlphaDummy341 A), (nb090AlphaDummy342 h)),
        ((nb090AlphaDummy334 A), (nb090AlphaDummy336 h)),
        ((nb090AlphaDummy333 A), (nb090AlphaDummy335 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy338 A))
          (Class.cv (nb090AlphaDummy333 A))) (Wff.neg
          (Wff.classEq (Class.cv (nb090AlphaDummy337 A))
            (synCun (synCphi (Class.cv (nb090AlphaDummy338 A))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy340 h))
          (Class.cv (nb090AlphaDummy335 h))) (Wff.neg
          (Wff.classEq (Class.cv (nb090AlphaDummy339 h))
            (synCun (synCphi (Class.cv (nb090AlphaDummy340 h))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_333_ne_338 A) (nb090_alphaDummy_335_ne_340 h) <|
      TAlphaVar.there (nb090_alphaDummy_333_ne_337 A) (nb090_alphaDummy_335_ne_339 h) <|
      TAlphaVar.there (nb090_alphaDummy_333_ne_367 A) (nb090_alphaDummy_335_ne_368 h) <|
      TAlphaVar.there (nb090_alphaDummy_333_ne_341 A) (nb090_alphaDummy_335_ne_342 h) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv ∪ ((synCvv)).fv) (by decide))
        (freshVar_injective (((Class.cv h)).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy334 A))).fv ∪ ((Class.cv (nb090AlphaDummy333
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy336 h))).fv ∪ ((Class.cv (nb090AlphaDummy335
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_338_ne_345 A) (nb090_alphaDummy_340_ne_347 h) <|
          TAlphaVar.there (nb090_alphaDummy_338_ne_346 A) (nb090_alphaDummy_340_ne_348 h) <|
          TAlphaVar.there (nb090_alphaDummy_338_ne_371 A) (nb090_alphaDummy_340_ne_372 h) <|
          TAlphaVar.there (nb090_alphaDummy_338_ne_369 A) (nb090_alphaDummy_340_ne_370 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy338 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy340 h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_345_ne_352 A) (nb090_alphaDummy_347_ne_355 h) <|
                  TAlphaVar.there (nb090_alphaDummy_345_ne_351 A) (nb090_alphaDummy_347_ne_354 h) <|
                  TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_352_ne_359 A)
                            (nb090_alphaDummy_355_ne_360 h) <| TAlphaVar.there
                            (nb090_alphaDummy_352_ne_357 A) (nb090_alphaDummy_355_ne_358 h) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb090_alphaDummy_353_ne_359 A)
                        (nb090_alphaDummy_356_ne_360 h) <| TAlphaVar.there
                        (nb090_alphaDummy_353_ne_357 A) (nb090_alphaDummy_356_ne_358 h) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_352_ne_363 A) (nb090_alphaDummy_355_ne_364 h) <|
                  TAlphaVar.there (nb090_alphaDummy_352_ne_361 A) (nb090_alphaDummy_355_ne_362 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy345 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy347 h))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_353_ne_365 A) (nb090_alphaDummy_356_ne_366 h) <|
              TAlphaVar.there (nb090_alphaDummy_353_ne_361 A) (nb090_alphaDummy_356_ne_362 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_345_ne_349 A) (nb090_alphaDummy_347_ne_350 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb090_alphaDummy_000_ne_334 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy334 A) := by
  unfold nb090AlphaDummy334
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0380 A) 1)

theorem nb090_alphaDummy_h_ne_336 (h : Var) : h ≠ (nb090AlphaDummy336 h) := by
  unfold nb090AlphaDummy336
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0381 h) 1)

theorem nb090_alphaDummy_000_ne_333 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy333 A) := by
  unfold nb090AlphaDummy333
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0380 A) 0)

theorem nb090_alphaDummy_h_ne_335 (h : Var) : h ≠ (nb090AlphaDummy335 h) := by
  unfold nb090AlphaDummy335
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0381 h) 0)

theorem nb090_alphaDummy_000_ne_331 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy331 A) := by
  unfold nb090AlphaDummy331
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0378 A) 0)

theorem nb090_alphaDummy_h_ne_332 (v h : Var) : h ≠ (nb090AlphaDummy332 v h) := by
  unfold nb090AlphaDummy332
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0379 v h) 0)

theorem nb090_alphaDummy_000_ne_329 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy329 A) := by
  unfold nb090AlphaDummy329
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0376 A) 0)

theorem nb090_alphaDummy_h_ne_330 (v h : Var) : h ≠ (nb090AlphaDummy330 v h) := by
  unfold nb090AlphaDummy330
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0377 v h) 0)

theorem nb090_alphaDummy_373_ne_382 (A : Class) :
    (nb090AlphaDummy373 A) ≠ (nb090AlphaDummy382 A) := by
  unfold nb090AlphaDummy382
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0420 A) 1)

theorem nb090_alphaDummy_374_ne_384 (v : Var) :
    (nb090AlphaDummy374 v) ≠ (nb090AlphaDummy384 v) := by
  unfold nb090AlphaDummy384
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0422 v) 1)

theorem nb090_alphaDummy_373_ne_381 (A : Class) :
    (nb090AlphaDummy373 A) ≠ (nb090AlphaDummy381 A) := by
  unfold nb090AlphaDummy381
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0420 A) 0)

theorem nb090_alphaDummy_374_ne_383 (v : Var) :
    (nb090AlphaDummy374 v) ≠ (nb090AlphaDummy383 v) := by
  unfold nb090AlphaDummy383
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0422 v) 0)

theorem nb090_alphaDummy_373_ne_411 (A : Class) :
    (nb090AlphaDummy373 A) ≠ (nb090AlphaDummy411 A) := by
  unfold nb090AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0424 A) 0)

theorem nb090_alphaDummy_374_ne_412 (v : Var) :
    (nb090AlphaDummy374 v) ≠ (nb090AlphaDummy412 v) := by
  unfold nb090AlphaDummy412
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0425 v) 0)

theorem nb090_alphaDummy_373_ne_385 (A : Class) :
    (nb090AlphaDummy373 A) ≠ (nb090AlphaDummy385 A) := by
  unfold nb090AlphaDummy385
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0421 A) 0)

theorem nb090_alphaDummy_374_ne_386 (v : Var) :
    (nb090AlphaDummy374 v) ≠ (nb090AlphaDummy386 v) := by
  unfold nb090AlphaDummy386
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0423 v) 0)

theorem nb090_alphaDummy_375_ne_417 (A : Class) :
    (nb090AlphaDummy375 A) ≠ (nb090AlphaDummy417 A) := by
  unfold nb090AlphaDummy417
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0430 A) 0)

theorem nb090_alphaDummy_376_ne_418 (v : Var) :
    (nb090AlphaDummy376 v) ≠ (nb090AlphaDummy418 v) := by
  unfold nb090AlphaDummy418
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0431 v) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0037`. -/
@[expose]
noncomputable def nb090SplitAlpha0037 (v : Var) (u : Var) (A : Class) (h : Var)
    (dv_h_v : h ≠ v) :
    TAlphaWff
      [((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.classEq (synCin (synCrn (Class.cv (nb090AlphaDummy000 A)))
          (synCfv (synC2nd) (Class.cv (nb090AlphaDummy002 A))))
        (synCrn (Class.cv (nb090AlphaDummy000 A))))
      (Wff.classEq (synCin (synCrn (Class.cv h)) (synCfv (synC2nd) (Class.cv v)))
        (synCrn (Class.cv h))) :=
  TAlphaWff.classEq
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0031 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_333_ne_338 A) (nb090_alphaDummy_335_ne_340 h) <|
                  TAlphaVar.there (nb090_alphaDummy_333_ne_337 A) (nb090_alphaDummy_335_ne_339 h) <|
                  TAlphaVar.there (nb090_alphaDummy_333_ne_367 A) (nb090_alphaDummy_335_ne_368 h) <|
                  TAlphaVar.there (nb090_alphaDummy_333_ne_341 A) (nb090_alphaDummy_335_ne_342 h) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv ∪ ((synCvv)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv h)).fv ∪ ((synCvv)).fv) (by decide)) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy334 A))).fv ∪ ((Class.cv
                        (nb090AlphaDummy333 A))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb090AlphaDummy336 h))).fv ∪ ((Class.cv
                        (nb090AlphaDummy335 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0032 v u A h)))) <|
          TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_334 A) (nb090_alphaDummy_h_ne_336 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_333 A) (nb090_alphaDummy_h_ne_335 h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_331 A) (nb090_alphaDummy_h_ne_332 v h) <|
          TAlphaVar.there (nb090_alphaDummy_000_ne_329 A) (nb090_alphaDummy_h_ne_330 v h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.objMem
            (TAlphaVar.there
                (freshVar_injective (((Class.cab (nb090AlphaDummy375 A) (Wff.classEq (Class.cab
                    (nb090AlphaDummy373 A) (synWbr (Class.cv (nb090AlphaDummy002 A)) (synC2nd)
                    (Class.cv (nb090AlphaDummy373 A)))) (synCsn (Class.cv (nb090AlphaDummy375
                    A)))))).fv) (by decide))
                (freshVar_injective (((Class.cab (nb090AlphaDummy376 v) (Wff.classEq (Class.cab
                    (nb090AlphaDummy374 v) (synWbr (Class.cv v) (synC2nd) (Class.cv
                    (nb090AlphaDummy374 v)))) (synCsn (Class.cv (nb090AlphaDummy376 v)))))).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0033 v u A h dv_h_v))) <|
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
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb090AlphaDummy002 A))).fv ∪ ((Class.cv
                        (nb090AlphaDummy373 A))).fv) (by decide))
                    (freshVar_injective (((Class.cv v)).fv ∪ ((Class.cv (nb090AlphaDummy374 v))).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0034 v u A h))) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
                (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
          TAlphaClass.reflOfReflOn
            ([((nb090AlphaDummy373 A), (nb090AlphaDummy374 v)), ((nb090AlphaDummy375 A),
                (nb090AlphaDummy376 v)), ((nb090AlphaDummy378 A), (nb090AlphaDummy380 v)),
                ((nb090AlphaDummy377 A), (nb090AlphaDummy379 v)), ((nb090AlphaDummy331 A),
                (nb090AlphaDummy332 v h)), ((nb090AlphaDummy329 A), (nb090AlphaDummy330 v h)),
                ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v), ((nb090AlphaDummy001 A),
                u), ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))])
            (synC2nd) (nb090WppRefl0124 v u A h)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_375_ne_417 A) (nb090_alphaDummy_376_ne_418 v) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0035 v u A h) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0036 v u A h))) <| TAlphaClass.cv <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_334 A) (nb090_alphaDummy_h_ne_336 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_333 A) (nb090_alphaDummy_h_ne_335 h) <|
  TAlphaVar.here _ _ _

theorem nb090_compact_fv_empty_0340 (A : Class) :
    (nb090AlphaDummy421 A) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
