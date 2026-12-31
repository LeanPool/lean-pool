/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C068C001Block012

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C068C001Part051`. -/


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

theorem nb068_alphaDummy_328_ne_333 : nb068AlphaDummy328 ≠ nb068AlphaDummy333 := by
  unfold nb068AlphaDummy333
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0342 0)

theorem nb068_alphaDummy_331_ne_334 (f : Var) :
    (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy334 f) := by
  unfold nb068AlphaDummy334
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0343 f) 0)

theorem nb068_alphaDummy_327_ne_333 : nb068AlphaDummy327 ≠ nb068AlphaDummy333 := by
  unfold nb068AlphaDummy333
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0340 0)

theorem nb068_alphaDummy_330_ne_334 (f : Var) :
    (nb068AlphaDummy330 f) ≠ (nb068AlphaDummy334 f) := by
  unfold nb068AlphaDummy334
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0341 f) 0)

theorem nb068_alphaDummy_327_ne_336 : nb068AlphaDummy327 ≠ nb068AlphaDummy336 := by
  unfold nb068AlphaDummy336
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0344 1)

theorem nb068_alphaDummy_330_ne_338 (f : Var) :
    (nb068AlphaDummy330 f) ≠ (nb068AlphaDummy338 f) := by
  unfold nb068AlphaDummy338
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0346 f) 1)

theorem nb068_alphaDummy_327_ne_335 : nb068AlphaDummy327 ≠ nb068AlphaDummy335 := by
  unfold nb068AlphaDummy335
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0344 0)

theorem nb068_alphaDummy_330_ne_337 (f : Var) :
    (nb068AlphaDummy330 f) ≠ (nb068AlphaDummy337 f) := by
  unfold nb068AlphaDummy337
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0346 f) 0)

theorem nb068_alphaDummy_327_ne_341 : nb068AlphaDummy327 ≠ nb068AlphaDummy341 := by
  unfold nb068AlphaDummy341
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0348 0)

theorem nb068_alphaDummy_330_ne_342 (f : Var) :
    (nb068AlphaDummy330 f) ≠ (nb068AlphaDummy342 f) := by
  unfold nb068AlphaDummy342
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0349 f) 0)

theorem nb068_alphaDummy_327_ne_339 : nb068AlphaDummy327 ≠ nb068AlphaDummy339 := by
  unfold nb068AlphaDummy339
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0345 0)

theorem nb068_alphaDummy_330_ne_340 (f : Var) :
    (nb068AlphaDummy330 f) ≠ (nb068AlphaDummy340 f) := by
  unfold nb068AlphaDummy340
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0347 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0141`. -/
@[expose]
noncomputable def nb068SplitAlpha0141 (x : Var) (y : Var) (f : Var) :
    TAlphaClass
      [((nb068AlphaDummy323), (nb068AlphaDummy324 f)), ((nb068AlphaDummy000), f),
        ((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Class.cab (nb068AlphaDummy325) (synWnan
          (Wff.classMem (Class.cv (nb068AlphaDummy325))
            (synCcom (synCcnv (Class.cv (nb068AlphaDummy000)))
              (synCcnv (synCcnv (Class.cv (nb068AlphaDummy000))))))
          (Wff.classMem (Class.cv (nb068AlphaDummy325)) (synCid))))
      (Class.cab (nb068AlphaDummy326 f) (synWnan
          (Wff.classMem (Class.cv (nb068AlphaDummy326 f))
            (synCcom (synCcnv (Class.cv f)) (synCcnv (synCcnv (Class.cv f)))))
          (Wff.classMem (Class.cv (nb068AlphaDummy326 f)) (synCid)))) :=
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_328_ne_333)
                (Ne.symm (nb068_alphaDummy_331_ne_334 f)) <| TAlphaVar.there
                (Ne.symm nb068_alphaDummy_327_ne_333) (Ne.symm (nb068_alphaDummy_330_ne_334 f)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb068_alphaDummy_327_ne_336 (nb068_alphaDummy_330_ne_338 f) <|
                  TAlphaVar.there nb068_alphaDummy_327_ne_335 (nb068_alphaDummy_330_ne_337 f) <|
                  TAlphaVar.there nb068_alphaDummy_327_ne_341 (nb068_alphaDummy_330_ne_342 f) <|
                  TAlphaVar.there nb068_alphaDummy_327_ne_339 (nb068_alphaDummy_330_ne_340 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((synCcnv (Class.cv (nb068AlphaDummy000)))).fv ∪ ((synCcnv
                        (synCcnv (Class.cv (nb068AlphaDummy000))))).fv) (by decide))
                    (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCcnv (synCcnv (Class.cv
                        f)))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb068AlphaDummy327))).fv ∪ ((Class.cv
                        (nb068AlphaDummy328))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb068AlphaDummy330 f))).fv ∪ ((Class.cv
                        (nb068AlphaDummy331 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.all (nb068SplitAlpha0090 x y f)))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0093 x y f))) <| TAlphaWff.ex <|
      TAlphaWff.neg (nb068SplitAlpha0140 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfReflOn
    ([((nb068AlphaDummy325), (nb068AlphaDummy326 f)), ((nb068AlphaDummy323), (nb068AlphaDummy324
        f)), ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y), ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))])
    (synCid) (nb068WppRefl0179 x y f)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0142`. -/
@[expose]
noncomputable def nb068SplitAlpha0142 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy351), (nb068AlphaDummy354 f)),
        ((nb068AlphaDummy350), (nb068AlphaDummy353 f)),
        ((nb068AlphaDummy349), (nb068AlphaDummy352 f)),
        ((nb068AlphaDummy347), (nb068AlphaDummy348 f)),
        ((nb068AlphaDummy343), (nb068AlphaDummy345 f)),
        ((nb068AlphaDummy344), (nb068AlphaDummy346 f)),
        ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
        ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
        ((nb068AlphaDummy341), (nb068AlphaDummy342 f)),
        ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy350)) (Class.cv (nb068AlphaDummy351)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy349))
            (synCun (Class.cv (nb068AlphaDummy350)) (Class.cv (nb068AlphaDummy351))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy353 f))
            (Class.cv (nb068AlphaDummy354 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy352 f))
            (synCun (Class.cv (nb068AlphaDummy353 f))
              (Class.cv (nb068AlphaDummy354 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_350_ne_357 (nb068_alphaDummy_353_ne_358 f) <|
              TAlphaVar.there nb068_alphaDummy_350_ne_355 (nb068_alphaDummy_353_ne_356 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_351_ne_357 (nb068_alphaDummy_354_ne_358 f) <|
          TAlphaVar.there nb068_alphaDummy_351_ne_355 (nb068_alphaDummy_354_ne_356 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_350_ne_361 (nb068_alphaDummy_353_ne_362 f) <|
      TAlphaVar.there nb068_alphaDummy_350_ne_359 (nb068_alphaDummy_353_ne_360 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_351_ne_363 (nb068_alphaDummy_354_ne_364 f) <|
  TAlphaVar.there nb068_alphaDummy_351_ne_359 (nb068_alphaDummy_354_ne_360 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0143`. -/
@[expose]
noncomputable def nb068SplitAlpha0143 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
        ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
        ((nb068AlphaDummy341), (nb068AlphaDummy342 f)),
        ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy335))
        (synCphi (Class.cv (nb068AlphaDummy336))))
      (Wff.classEq (Class.cv (nb068AlphaDummy337 f))
        (synCphi (Class.cv (nb068AlphaDummy338 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there (freshVar_injective
          (((Class.cv (nb068AlphaDummy327))).fv ∪ ((Class.cv (nb068AlphaDummy328))).fv)
          (by decide)) (freshVar_injective (((Class.cv (nb068AlphaDummy330 f))).fv ∪
            ((Class.cv (nb068AlphaDummy331 f))).fv) (by decide)) (TAlphaVar.here _ _ _)))
    (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb068AlphaDummy336) ≠ (nb068AlphaDummy343) from (by
                    unfold nb068AlphaDummy343;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0350) 0))))
                (show (nb068AlphaDummy338 f) ≠ (nb068AlphaDummy345 f) from (by
                    unfold nb068AlphaDummy345;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0351 f) 0))))
                (TAlphaVar.there (show (nb068AlphaDummy336) ≠ (nb068AlphaDummy344) from
                    (by
                      unfold nb068AlphaDummy344;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0350) 1))))
                  (show (nb068AlphaDummy338 f) ≠ (nb068AlphaDummy346 f) from (by
                      unfold nb068AlphaDummy346;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0351 f) 1))))
                  (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy336))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy338 f))).fv) (by decide))
                (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
                  (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cv (TAlphaVar.there
                                  (show (nb068AlphaDummy343) ≠ (nb068AlphaDummy350) from
                                    (by
                                      unfold nb068AlphaDummy350;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0354)
                                              1)))) (show
                                    (nb068AlphaDummy345 f) ≠ (nb068AlphaDummy353 f) from
                                    (by
                                      unfold nb068AlphaDummy353;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0355 f)
                                              1)))) (TAlphaVar.there (show
                                      (nb068AlphaDummy343) ≠ (nb068AlphaDummy349) from (by
                                        unfold nb068AlphaDummy349;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0354)
                                                0)))) (show (nb068AlphaDummy345 f) ≠
                                        (nb068AlphaDummy352 f) from (by
                                        unfold nb068AlphaDummy352;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0355 f)
                                                0)))) (TAlphaVar.there (show
                                        (nb068AlphaDummy343) ≠ (nb068AlphaDummy347) from
                                        (by
                                          unfold nb068AlphaDummy347;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar (nb068_support_mem_0352)
                                                  0)))) (show (nb068AlphaDummy345 f) ≠
        (nb068AlphaDummy348 f) from (by
                                          unfold nb068AlphaDummy348;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar
                                                  (nb068_support_mem_0353 f) 0))))
                                      (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                  (TAlphaClass.reflOfClosed
                                    [((nb068AlphaDummy351), (nb068AlphaDummy354 f)),
                                      ((nb068AlphaDummy350), (nb068AlphaDummy353 f)),
                                      ((nb068AlphaDummy349), (nb068AlphaDummy352 f)),
                                      ((nb068AlphaDummy347), (nb068AlphaDummy348 f)),
                                      ((nb068AlphaDummy343), (nb068AlphaDummy345 f)),
                                      ((nb068AlphaDummy344), (nb068AlphaDummy346 f)),
                                      ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
                                      ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
                                      ((nb068AlphaDummy341), (nb068AlphaDummy342 f)),
                                      ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
                                      ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                                      ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                                      ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                                      ((nb068AlphaDummy000), f),
                                      ((nb068AlphaDummy002), y),
                                      ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                        (nb068AlphaDummy004 x y f))]
                                    (synC1c) (by simp only [fv_syn_c1c])))
                                (TAlphaWff.neg (nb068SplitAlpha0142 x y f))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy343) ≠ (nb068AlphaDummy347) from (by
                              unfold nb068AlphaDummy347;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0352) 0))))
                          (show (nb068AlphaDummy345 f) ≠ (nb068AlphaDummy348 f) from (by
                              unfold nb068AlphaDummy348;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0353 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy347), (nb068AlphaDummy348 f)),
                          ((nb068AlphaDummy343), (nb068AlphaDummy345 f)),
                          ((nb068AlphaDummy344), (nb068AlphaDummy346 f)),
                          ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
                          ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
                          ((nb068AlphaDummy341), (nb068AlphaDummy342 f)),
                          ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                      (TAlphaVar.there
                        (show (nb068AlphaDummy343) ≠ (nb068AlphaDummy347) from (by
                            unfold nb068AlphaDummy347;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0352) 0))))
                        (show (nb068AlphaDummy345 f) ≠ (nb068AlphaDummy348 f) from (by
                            unfold nb068AlphaDummy348;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0353 f) 0))))
                        (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem
                      (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy343) ≠ (nb068AlphaDummy347) from (by
                              unfold nb068AlphaDummy347;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0352) 0))))
                          (show (nb068AlphaDummy345 f) ≠ (nb068AlphaDummy348 f) from (by
                              unfold nb068AlphaDummy348;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0353 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy347), (nb068AlphaDummy348 f)),
                          ((nb068AlphaDummy343), (nb068AlphaDummy345 f)),
                          ((nb068AlphaDummy344), (nb068AlphaDummy346 f)),
                          ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
                          ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
                          ((nb068AlphaDummy341), (nb068AlphaDummy342 f)),
                          ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0144`. -/
@[expose]
noncomputable def nb068SplitAlpha0144 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy351), (nb068AlphaDummy354 f)),
        ((nb068AlphaDummy350), (nb068AlphaDummy353 f)),
        ((nb068AlphaDummy349), (nb068AlphaDummy352 f)),
        ((nb068AlphaDummy347), (nb068AlphaDummy348 f)),
        ((nb068AlphaDummy343), (nb068AlphaDummy345 f)),
        ((nb068AlphaDummy344), (nb068AlphaDummy346 f)),
        ((nb068AlphaDummy369), (nb068AlphaDummy370 f)),
        ((nb068AlphaDummy367), (nb068AlphaDummy368 f)),
        ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
        ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
        ((nb068AlphaDummy365), (nb068AlphaDummy366 f)),
        ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy350)) (Class.cv (nb068AlphaDummy351)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy349))
            (synCun (Class.cv (nb068AlphaDummy350)) (Class.cv (nb068AlphaDummy351))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy353 f))
            (Class.cv (nb068AlphaDummy354 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy352 f))
            (synCun (Class.cv (nb068AlphaDummy353 f))
              (Class.cv (nb068AlphaDummy354 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_350_ne_357 (nb068_alphaDummy_353_ne_358 f) <|
              TAlphaVar.there nb068_alphaDummy_350_ne_355 (nb068_alphaDummy_353_ne_356 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_351_ne_357 (nb068_alphaDummy_354_ne_358 f) <|
          TAlphaVar.there nb068_alphaDummy_351_ne_355 (nb068_alphaDummy_354_ne_356 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_350_ne_361 (nb068_alphaDummy_353_ne_362 f) <|
      TAlphaVar.there nb068_alphaDummy_350_ne_359 (nb068_alphaDummy_353_ne_360 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy343))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy345 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_351_ne_363 (nb068_alphaDummy_354_ne_364 f) <|
  TAlphaVar.there nb068_alphaDummy_351_ne_359 (nb068_alphaDummy_354_ne_360 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0145`. -/
@[expose]
noncomputable def nb068SplitAlpha0145 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy343), (nb068AlphaDummy345 f)),
        ((nb068AlphaDummy344), (nb068AlphaDummy346 f)),
        ((nb068AlphaDummy369), (nb068AlphaDummy370 f)),
        ((nb068AlphaDummy367), (nb068AlphaDummy368 f)),
        ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
        ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
        ((nb068AlphaDummy365), (nb068AlphaDummy366 f)),
        ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy343))
          (Class.cv (nb068AlphaDummy336))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy344))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy343)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy343)) (synC1c))
              (Class.cv (nb068AlphaDummy343))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy345 f))
          (Class.cv (nb068AlphaDummy338 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy346 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy345 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy345 f)) (synC1c))
              (Class.cv (nb068AlphaDummy345 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_336_ne_343 (nb068_alphaDummy_338_ne_345 f) <|
      TAlphaVar.there nb068_alphaDummy_336_ne_344 (nb068_alphaDummy_338_ne_346 f) <|
      TAlphaVar.there nb068_alphaDummy_336_ne_369 (nb068_alphaDummy_338_ne_370 f) <|
      TAlphaVar.there nb068_alphaDummy_336_ne_367 (nb068_alphaDummy_338_ne_368 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy336))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy338 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_343_ne_350 (nb068_alphaDummy_345_ne_353 f) <|
              TAlphaVar.there nb068_alphaDummy_343_ne_349 (nb068_alphaDummy_345_ne_352 f) <|
              TAlphaVar.there nb068_alphaDummy_343_ne_347 (nb068_alphaDummy_345_ne_348 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0144 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_343_ne_347 (nb068_alphaDummy_345_ne_348 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_343_ne_347 (nb068_alphaDummy_345_ne_348 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_343_ne_347 (nb068_alphaDummy_345_ne_348 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part052`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0146`. -/
@[expose]
noncomputable def nb068SplitAlpha0146 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy365), (nb068AlphaDummy366 f)),
        ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy365))
          (Class.cab (nb068AlphaDummy335)
            (synWrex (nb068AlphaDummy336) (Class.cv (nb068AlphaDummy328))
              (Wff.classEq (Class.cv (nb068AlphaDummy335))
                (synCun (synCphi (Class.cv (nb068AlphaDummy336))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy365))
            (Class.cab (nb068AlphaDummy335)
              (synWrex (nb068AlphaDummy336) (Class.cv (nb068AlphaDummy328))
                (Wff.classEq (Class.cv (nb068AlphaDummy335))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy336)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy366 f))
          (Class.cab (nb068AlphaDummy337 f)
            (synWrex (nb068AlphaDummy338 f) (Class.cv (nb068AlphaDummy331 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy337 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy338 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy366 f))
            (Class.cab (nb068AlphaDummy337 f)
              (synWrex (nb068AlphaDummy338 f) (Class.cv (nb068AlphaDummy331 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy337 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy338 f)))
                    (synCsn (synC0c))))))))) :=
  (TAlphaWff.imp (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
        (TAlphaWff.ex (TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                (TAlphaVar.there (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy336) from
                    (by
                      unfold nb068AlphaDummy336;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0372) 1))))
                  (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy338 f) from (by
                      unfold nb068AlphaDummy338;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0374 f) 1))))
                  (TAlphaVar.there (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy335) from
                      (by
                        unfold nb068AlphaDummy335;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0372) 0))))
                    (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy337 f) from (by
                        unfold nb068AlphaDummy337;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0374 f) 0)))) (TAlphaVar.there
                      (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy365) from (by
                          unfold nb068AlphaDummy365;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0376) 0))))
                      (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy366 f) from (by
                          unfold nb068AlphaDummy366;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0377 f) 0))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy339) from (by
                            unfold nb068AlphaDummy339;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0373) 0))))
                        (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy340 f) from (by
                            unfold nb068AlphaDummy340;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0375 f) 0))))
                        (TAlphaVar.here _ _ _))))))) (TAlphaWff.classEq (TAlphaClass.cv
                (TAlphaVar.there (freshVar_injective (((Class.cv (nb068AlphaDummy327))).fv ∪
                      ((Class.cv (nb068AlphaDummy328))).fv) (by decide)) (freshVar_injective
                    (((Class.cv (nb068AlphaDummy330 f))).fv ∪
                      ((Class.cv (nb068AlphaDummy331 f))).fv) (by decide))
                  (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
                        (TAlphaWff.neg (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cab (TAlphaWff.ex
                                  (TAlphaWff.neg (nb068SplitAlpha0145 x y f)))))
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cab (TAlphaWff.ex
                                  (TAlphaWff.neg (nb068SplitAlpha0145 x y f)))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy367), (nb068AlphaDummy368 f)),
                          ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
                          ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
                          ((nb068AlphaDummy365), (nb068AlphaDummy366 f)),
                          ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCcompl (synCsn (synC0c)))
                        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])))))))))))
    (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
          (TAlphaWff.ex (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy336) from
                      (by
                        unfold nb068AlphaDummy336;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0372) 1))))
                    (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy338 f) from (by
                        unfold nb068AlphaDummy338;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0374 f) 1)))) (TAlphaVar.there
                      (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy335) from (by
                          unfold nb068AlphaDummy335;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0372) 0))))
                      (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy337 f) from (by
                          unfold nb068AlphaDummy337;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0374 f) 0))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy365) from (by
                            unfold nb068AlphaDummy365;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0376) 0))))
                        (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy366 f) from (by
                            unfold nb068AlphaDummy366;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0377 f) 0))))
                        (TAlphaVar.there
                          (show (nb068AlphaDummy328) ≠ (nb068AlphaDummy339) from (by
                              unfold nb068AlphaDummy339;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0373) 0))))
                          (show (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy340 f) from (by
                              unfold nb068AlphaDummy340;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0375 f) 0))))
                          (TAlphaVar.here _ _ _))))))) (TAlphaWff.classEq (TAlphaClass.cv
                  (TAlphaVar.there (freshVar_injective
                      (((Class.cv (nb068AlphaDummy327))).fv ∪
                        ((Class.cv (nb068AlphaDummy328))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb068AlphaDummy330 f))).fv ∪
                        ((Class.cv (nb068AlphaDummy331 f))).fv) (by decide))
                    (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.conj
                              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                (TAlphaClass.cab (TAlphaWff.ex
                                    (TAlphaWff.neg (nb068SplitAlpha0145 x y f)))))
                              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                (TAlphaClass.cab (TAlphaWff.ex
                                    (TAlphaWff.neg (nb068SplitAlpha0145 x y f)))))))))
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                        (TAlphaClass.reflOfClosed
                          [((nb068AlphaDummy367), (nb068AlphaDummy368 f)),
                            ((nb068AlphaDummy336), (nb068AlphaDummy338 f)),
                            ((nb068AlphaDummy335), (nb068AlphaDummy337 f)),
                            ((nb068AlphaDummy365), (nb068AlphaDummy366 f)),
                            ((nb068AlphaDummy339), (nb068AlphaDummy340 f)),
                            ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                            ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                            ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                            ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                            ((nb068AlphaDummy001), x),
                            ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                          (synCcompl (synCsn (synC0c))) (by
                            simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0147`. -/
@[expose]
noncomputable def nb068SplitAlpha0147 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy387), (nb068AlphaDummy390 f)),
        ((nb068AlphaDummy386), (nb068AlphaDummy389 f)),
        ((nb068AlphaDummy385), (nb068AlphaDummy388 f)),
        ((nb068AlphaDummy383), (nb068AlphaDummy384 f)),
        ((nb068AlphaDummy379), (nb068AlphaDummy381 f)),
        ((nb068AlphaDummy380), (nb068AlphaDummy382 f)),
        ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
        ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
        ((nb068AlphaDummy377), (nb068AlphaDummy378 f)),
        ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy386)) (Class.cv (nb068AlphaDummy387)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy385))
            (synCun (Class.cv (nb068AlphaDummy386)) (Class.cv (nb068AlphaDummy387))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy389 f))
            (Class.cv (nb068AlphaDummy390 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy388 f))
            (synCun (Class.cv (nb068AlphaDummy389 f))
              (Class.cv (nb068AlphaDummy390 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_386_ne_393 (nb068_alphaDummy_389_ne_394 f) <|
              TAlphaVar.there nb068_alphaDummy_386_ne_391 (nb068_alphaDummy_389_ne_392 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_387_ne_393 (nb068_alphaDummy_390_ne_394 f) <|
          TAlphaVar.there nb068_alphaDummy_387_ne_391 (nb068_alphaDummy_390_ne_392 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_386_ne_397 (nb068_alphaDummy_389_ne_398 f) <|
      TAlphaVar.there nb068_alphaDummy_386_ne_395 (nb068_alphaDummy_389_ne_396 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_387_ne_399 (nb068_alphaDummy_390_ne_400 f) <|
  TAlphaVar.there nb068_alphaDummy_387_ne_395 (nb068_alphaDummy_390_ne_396 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0148`. -/
@[expose]
noncomputable def nb068SplitAlpha0148 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
        ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
        ((nb068AlphaDummy377), (nb068AlphaDummy378 f)),
        ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy371))
        (synCphi (Class.cv (nb068AlphaDummy372))))
      (Wff.classEq (Class.cv (nb068AlphaDummy373 f))
        (synCphi (Class.cv (nb068AlphaDummy374 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there (freshVar_injective
          (((Class.cv (nb068AlphaDummy327))).fv ∪ ((Class.cv (nb068AlphaDummy329))).fv)
          (by decide)) (freshVar_injective (((Class.cv (nb068AlphaDummy330 f))).fv ∪
            ((Class.cv (nb068AlphaDummy332 f))).fv) (by decide)) (TAlphaVar.here _ _ _)))
    (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb068AlphaDummy372) ≠ (nb068AlphaDummy379) from (by
                    unfold nb068AlphaDummy379;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0388) 0))))
                (show (nb068AlphaDummy374 f) ≠ (nb068AlphaDummy381 f) from (by
                    unfold nb068AlphaDummy381;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0389 f) 0))))
                (TAlphaVar.there (show (nb068AlphaDummy372) ≠ (nb068AlphaDummy380) from
                    (by
                      unfold nb068AlphaDummy380;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0388) 1))))
                  (show (nb068AlphaDummy374 f) ≠ (nb068AlphaDummy382 f) from (by
                      unfold nb068AlphaDummy382;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0389 f) 1))))
                  (TAlphaVar.here _ _ _))))) (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy372))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy374 f))).fv) (by decide))
                (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
                  (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cv (TAlphaVar.there
                                  (show (nb068AlphaDummy379) ≠ (nb068AlphaDummy386) from
                                    (by
                                      unfold nb068AlphaDummy386;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0392)
                                              1)))) (show
                                    (nb068AlphaDummy381 f) ≠ (nb068AlphaDummy389 f) from
                                    (by
                                      unfold nb068AlphaDummy389;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0393 f)
                                              1)))) (TAlphaVar.there (show
                                      (nb068AlphaDummy379) ≠ (nb068AlphaDummy385) from (by
                                        unfold nb068AlphaDummy385;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0392)
                                                0)))) (show (nb068AlphaDummy381 f) ≠
                                        (nb068AlphaDummy388 f) from (by
                                        unfold nb068AlphaDummy388;
                                        with_reducible
                                          exact
                                            (Nat.ne_of_lt
                                              (mem_lt_freshVar (nb068_support_mem_0393 f)
                                                0)))) (TAlphaVar.there (show
                                        (nb068AlphaDummy379) ≠ (nb068AlphaDummy383) from
                                        (by
                                          unfold nb068AlphaDummy383;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar (nb068_support_mem_0390)
                                                  0)))) (show (nb068AlphaDummy381 f) ≠
        (nb068AlphaDummy384 f) from (by
                                          unfold nb068AlphaDummy384;
                                          with_reducible
                                            exact
                                              (Nat.ne_of_lt
                                                (mem_lt_freshVar
                                                  (nb068_support_mem_0391 f) 0))))
                                      (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                  (TAlphaClass.reflOfClosed
                                    [((nb068AlphaDummy387), (nb068AlphaDummy390 f)),
                                      ((nb068AlphaDummy386), (nb068AlphaDummy389 f)),
                                      ((nb068AlphaDummy385), (nb068AlphaDummy388 f)),
                                      ((nb068AlphaDummy383), (nb068AlphaDummy384 f)),
                                      ((nb068AlphaDummy379), (nb068AlphaDummy381 f)),
                                      ((nb068AlphaDummy380), (nb068AlphaDummy382 f)),
                                      ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
                                      ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
                                      ((nb068AlphaDummy377), (nb068AlphaDummy378 f)),
                                      ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
                                      ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                                      ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                                      ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                                      ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                                      ((nb068AlphaDummy000), f),
                                      ((nb068AlphaDummy002), y),
                                      ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                        (nb068AlphaDummy004 x y f))]
                                    (synC1c) (by simp only [fv_syn_c1c])))
                                (TAlphaWff.neg (nb068SplitAlpha0147 x y f))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy379) ≠ (nb068AlphaDummy383) from (by
                              unfold nb068AlphaDummy383;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0390) 0))))
                          (show (nb068AlphaDummy381 f) ≠ (nb068AlphaDummy384 f) from (by
                              unfold nb068AlphaDummy384;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0391 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy383), (nb068AlphaDummy384 f)),
                          ((nb068AlphaDummy379), (nb068AlphaDummy381 f)),
                          ((nb068AlphaDummy380), (nb068AlphaDummy382 f)),
                          ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
                          ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
                          ((nb068AlphaDummy377), (nb068AlphaDummy378 f)),
                          ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                      (TAlphaVar.there
                        (show (nb068AlphaDummy379) ≠ (nb068AlphaDummy383) from (by
                            unfold nb068AlphaDummy383;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0390) 0))))
                        (show (nb068AlphaDummy381 f) ≠ (nb068AlphaDummy384 f) from (by
                            unfold nb068AlphaDummy384;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0391 f) 0))))
                        (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem
                      (TAlphaClass.cv (TAlphaVar.there
                          (show (nb068AlphaDummy379) ≠ (nb068AlphaDummy383) from (by
                              unfold nb068AlphaDummy383;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0390) 0))))
                          (show (nb068AlphaDummy381 f) ≠ (nb068AlphaDummy384 f) from (by
                              unfold nb068AlphaDummy384;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0391 f) 0))))
                          (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy383), (nb068AlphaDummy384 f)),
                          ((nb068AlphaDummy379), (nb068AlphaDummy381 f)),
                          ((nb068AlphaDummy380), (nb068AlphaDummy382 f)),
                          ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
                          ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
                          ((nb068AlphaDummy377), (nb068AlphaDummy378 f)),
                          ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCnnc) (by simp only [fv_syn_cnnc]))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0149`. -/
@[expose]
noncomputable def nb068SplitAlpha0149 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy387), (nb068AlphaDummy390 f)),
        ((nb068AlphaDummy386), (nb068AlphaDummy389 f)),
        ((nb068AlphaDummy385), (nb068AlphaDummy388 f)),
        ((nb068AlphaDummy383), (nb068AlphaDummy384 f)),
        ((nb068AlphaDummy379), (nb068AlphaDummy381 f)),
        ((nb068AlphaDummy380), (nb068AlphaDummy382 f)),
        ((nb068AlphaDummy405), (nb068AlphaDummy406 f)),
        ((nb068AlphaDummy403), (nb068AlphaDummy404 f)),
        ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
        ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
        ((nb068AlphaDummy401), (nb068AlphaDummy402 f)),
        ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy386)) (Class.cv (nb068AlphaDummy387)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy385))
            (synCun (Class.cv (nb068AlphaDummy386)) (Class.cv (nb068AlphaDummy387))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy389 f))
            (Class.cv (nb068AlphaDummy390 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy388 f))
            (synCun (Class.cv (nb068AlphaDummy389 f))
              (Class.cv (nb068AlphaDummy390 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_386_ne_393 (nb068_alphaDummy_389_ne_394 f) <|
              TAlphaVar.there nb068_alphaDummy_386_ne_391 (nb068_alphaDummy_389_ne_392 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_387_ne_393 (nb068_alphaDummy_390_ne_394 f) <|
          TAlphaVar.there nb068_alphaDummy_387_ne_391 (nb068_alphaDummy_390_ne_392 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_386_ne_397 (nb068_alphaDummy_389_ne_398 f) <|
      TAlphaVar.there nb068_alphaDummy_386_ne_395 (nb068_alphaDummy_389_ne_396 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy379))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy381 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_387_ne_399 (nb068_alphaDummy_390_ne_400 f) <|
  TAlphaVar.there nb068_alphaDummy_387_ne_395 (nb068_alphaDummy_390_ne_396 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part053`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0150`. -/
@[expose]
noncomputable def nb068SplitAlpha0150 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy379), (nb068AlphaDummy381 f)),
        ((nb068AlphaDummy380), (nb068AlphaDummy382 f)),
        ((nb068AlphaDummy405), (nb068AlphaDummy406 f)),
        ((nb068AlphaDummy403), (nb068AlphaDummy404 f)),
        ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
        ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
        ((nb068AlphaDummy401), (nb068AlphaDummy402 f)),
        ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy379))
          (Class.cv (nb068AlphaDummy372))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy380))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy379)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy379)) (synC1c))
              (Class.cv (nb068AlphaDummy379))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy381 f))
          (Class.cv (nb068AlphaDummy374 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy382 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy381 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy381 f)) (synC1c))
              (Class.cv (nb068AlphaDummy381 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_372_ne_379 (nb068_alphaDummy_374_ne_381 f) <|
      TAlphaVar.there nb068_alphaDummy_372_ne_380 (nb068_alphaDummy_374_ne_382 f) <|
      TAlphaVar.there nb068_alphaDummy_372_ne_405 (nb068_alphaDummy_374_ne_406 f) <|
      TAlphaVar.there nb068_alphaDummy_372_ne_403 (nb068_alphaDummy_374_ne_404 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy372))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy374 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_379_ne_386 (nb068_alphaDummy_381_ne_389 f) <|
              TAlphaVar.there nb068_alphaDummy_379_ne_385 (nb068_alphaDummy_381_ne_388 f) <|
              TAlphaVar.there nb068_alphaDummy_379_ne_383 (nb068_alphaDummy_381_ne_384 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0149 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_379_ne_383 (nb068_alphaDummy_381_ne_384 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_379_ne_383 (nb068_alphaDummy_381_ne_384 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_379_ne_383 (nb068_alphaDummy_381_ne_384 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0151`. -/
@[expose]
noncomputable def nb068SplitAlpha0151 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy401), (nb068AlphaDummy402 f)),
        ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy401))
          (Class.cab (nb068AlphaDummy371)
            (synWrex (nb068AlphaDummy372) (Class.cv (nb068AlphaDummy329))
              (Wff.classEq (Class.cv (nb068AlphaDummy371))
                (synCun (synCphi (Class.cv (nb068AlphaDummy372))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy401))
            (Class.cab (nb068AlphaDummy371)
              (synWrex (nb068AlphaDummy372) (Class.cv (nb068AlphaDummy329))
                (Wff.classEq (Class.cv (nb068AlphaDummy371))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy372)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy402 f))
          (Class.cab (nb068AlphaDummy373 f)
            (synWrex (nb068AlphaDummy374 f) (Class.cv (nb068AlphaDummy332 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy373 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy374 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy402 f))
            (Class.cab (nb068AlphaDummy373 f)
              (synWrex (nb068AlphaDummy374 f) (Class.cv (nb068AlphaDummy332 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy373 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy374 f)))
                    (synCsn (synC0c))))))))) :=
  (TAlphaWff.imp (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
        (TAlphaWff.ex (TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                (TAlphaVar.there (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy372) from
                    (by
                      unfold nb068AlphaDummy372;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0410) 1))))
                  (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy374 f) from (by
                      unfold nb068AlphaDummy374;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0412 f) 1))))
                  (TAlphaVar.there (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy371) from
                      (by
                        unfold nb068AlphaDummy371;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0410) 0))))
                    (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy373 f) from (by
                        unfold nb068AlphaDummy373;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0412 f) 0)))) (TAlphaVar.there
                      (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy401) from (by
                          unfold nb068AlphaDummy401;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0414) 0))))
                      (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy402 f) from (by
                          unfold nb068AlphaDummy402;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0415 f) 0))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy375) from (by
                            unfold nb068AlphaDummy375;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0411) 0))))
                        (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy376 f) from (by
                            unfold nb068AlphaDummy376;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0413 f) 0))))
                        (TAlphaVar.here _ _ _))))))) (TAlphaWff.classEq (TAlphaClass.cv
                (TAlphaVar.there (freshVar_injective (((Class.cv (nb068AlphaDummy327))).fv ∪
                      ((Class.cv (nb068AlphaDummy329))).fv) (by decide)) (freshVar_injective
                    (((Class.cv (nb068AlphaDummy330 f))).fv ∪
                      ((Class.cv (nb068AlphaDummy332 f))).fv) (by decide))
                  (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
                        (TAlphaWff.neg (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cab (TAlphaWff.ex
                                  (TAlphaWff.neg (nb068SplitAlpha0150 x y f)))))
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.cab (TAlphaWff.ex
                                  (TAlphaWff.neg (nb068SplitAlpha0150 x y f)))))))))
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy403), (nb068AlphaDummy404 f)),
                          ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
                          ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
                          ((nb068AlphaDummy401), (nb068AlphaDummy402 f)),
                          ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synCcompl (synCsn (synC0c)))
                        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])))))))))))
    (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
          (TAlphaWff.ex (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy372) from
                      (by
                        unfold nb068AlphaDummy372;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0410) 1))))
                    (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy374 f) from (by
                        unfold nb068AlphaDummy374;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0412 f) 1)))) (TAlphaVar.there
                      (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy371) from (by
                          unfold nb068AlphaDummy371;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0410) 0))))
                      (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy373 f) from (by
                          unfold nb068AlphaDummy373;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0412 f) 0))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy401) from (by
                            unfold nb068AlphaDummy401;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0414) 0))))
                        (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy402 f) from (by
                            unfold nb068AlphaDummy402;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0415 f) 0))))
                        (TAlphaVar.there
                          (show (nb068AlphaDummy329) ≠ (nb068AlphaDummy375) from (by
                              unfold nb068AlphaDummy375;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0411) 0))))
                          (show (nb068AlphaDummy332 f) ≠ (nb068AlphaDummy376 f) from (by
                              unfold nb068AlphaDummy376;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0413 f) 0))))
                          (TAlphaVar.here _ _ _))))))) (TAlphaWff.classEq (TAlphaClass.cv
                  (TAlphaVar.there (freshVar_injective
                      (((Class.cv (nb068AlphaDummy327))).fv ∪
                        ((Class.cv (nb068AlphaDummy329))).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb068AlphaDummy330 f))).fv ∪
                        ((Class.cv (nb068AlphaDummy332 f))).fv) (by decide))
                    (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                        (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.conj
                              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                (TAlphaClass.cab (TAlphaWff.ex
                                    (TAlphaWff.neg (nb068SplitAlpha0150 x y f)))))
                              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                                (TAlphaClass.cab (TAlphaWff.ex
                                    (TAlphaWff.neg (nb068SplitAlpha0150 x y f)))))))))
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                        (TAlphaClass.reflOfClosed
                          [((nb068AlphaDummy403), (nb068AlphaDummy404 f)),
                            ((nb068AlphaDummy372), (nb068AlphaDummy374 f)),
                            ((nb068AlphaDummy371), (nb068AlphaDummy373 f)),
                            ((nb068AlphaDummy401), (nb068AlphaDummy402 f)),
                            ((nb068AlphaDummy375), (nb068AlphaDummy376 f)),
                            ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                            ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                            ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                            ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                            ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                            ((nb068AlphaDummy001), x),
                            ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                          (synCcompl (synCsn (synC0c))) (by
                            simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])))))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0152`. -/
@[expose]
noncomputable def nb068SplitAlpha0152 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy429), (nb068AlphaDummy432 f)),
        ((nb068AlphaDummy428), (nb068AlphaDummy431 f)),
        ((nb068AlphaDummy427), (nb068AlphaDummy430 f)),
        ((nb068AlphaDummy425), (nb068AlphaDummy426 f)),
        ((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
        ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
        ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
        ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
        ((nb068AlphaDummy419), (nb068AlphaDummy420 f)),
        ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy428)) (Class.cv (nb068AlphaDummy429)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy427))
            (synCun (Class.cv (nb068AlphaDummy428)) (Class.cv (nb068AlphaDummy429))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy431 f))
            (Class.cv (nb068AlphaDummy432 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy430 f))
            (synCun (Class.cv (nb068AlphaDummy431 f))
              (Class.cv (nb068AlphaDummy432 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_428_ne_435 (nb068_alphaDummy_431_ne_436 f) <|
              TAlphaVar.there nb068_alphaDummy_428_ne_433 (nb068_alphaDummy_431_ne_434 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_429_ne_435 (nb068_alphaDummy_432_ne_436 f) <|
          TAlphaVar.there nb068_alphaDummy_429_ne_433 (nb068_alphaDummy_432_ne_434 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_428_ne_439 (nb068_alphaDummy_431_ne_440 f) <|
      TAlphaVar.there nb068_alphaDummy_428_ne_437 (nb068_alphaDummy_431_ne_438 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_429_ne_441 (nb068_alphaDummy_432_ne_442 f) <|
  TAlphaVar.there nb068_alphaDummy_429_ne_437 (nb068_alphaDummy_432_ne_438 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_421_ne_428 : nb068AlphaDummy421 ≠ nb068AlphaDummy428 := by
  unfold nb068AlphaDummy428
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0434 1)

theorem nb068_alphaDummy_423_ne_431 (f : Var) :
    (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy431 f) := by
  unfold nb068AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0435 f) 1)

theorem nb068_alphaDummy_421_ne_427 : nb068AlphaDummy421 ≠ nb068AlphaDummy427 := by
  unfold nb068AlphaDummy427
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0434 0)

theorem nb068_alphaDummy_423_ne_430 (f : Var) :
    (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy430 f) := by
  unfold nb068AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0435 f) 0)

theorem nb068_alphaDummy_421_ne_425 : nb068AlphaDummy421 ≠ nb068AlphaDummy425 := by
  unfold nb068AlphaDummy425
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0432 0)

theorem nb068_alphaDummy_423_ne_426 (f : Var) :
    (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy426 f) := by
  unfold nb068AlphaDummy426
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0433 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0153`. -/
@[expose]
noncomputable def nb068SplitAlpha0153 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
        ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
        ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
        ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
        ((nb068AlphaDummy419), (nb068AlphaDummy420 f)),
        ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy421))
          (Class.cv (nb068AlphaDummy414))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy422))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy421)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy421)) (synC1c))
              (Class.cv (nb068AlphaDummy421))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy423 f))
          (Class.cv (nb068AlphaDummy416 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy424 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy423 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy423 f)) (synC1c))
              (Class.cv (nb068AlphaDummy423 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_414_ne_421 (nb068_alphaDummy_416_ne_423 f) <|
      TAlphaVar.there nb068_alphaDummy_414_ne_422 (nb068_alphaDummy_416_ne_424 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy414))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy416 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_421_ne_428 (nb068_alphaDummy_423_ne_431 f) <|
              TAlphaVar.there nb068_alphaDummy_421_ne_427 (nb068_alphaDummy_423_ne_430 f) <|
              TAlphaVar.there nb068_alphaDummy_421_ne_425 (nb068_alphaDummy_423_ne_426 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0152 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_421_ne_425 (nb068_alphaDummy_423_ne_426 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_421_ne_425 (nb068_alphaDummy_423_ne_426 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_421_ne_425 (nb068_alphaDummy_423_ne_426 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part054`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0154`. -/
@[expose]
noncomputable def nb068SplitAlpha0154 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy429), (nb068AlphaDummy432 f)),
        ((nb068AlphaDummy428), (nb068AlphaDummy431 f)),
        ((nb068AlphaDummy427), (nb068AlphaDummy430 f)),
        ((nb068AlphaDummy425), (nb068AlphaDummy426 f)),
        ((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
        ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
        ((nb068AlphaDummy447), (nb068AlphaDummy448 f)),
        ((nb068AlphaDummy445), (nb068AlphaDummy446 f)),
        ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
        ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
        ((nb068AlphaDummy443), (nb068AlphaDummy444 f)),
        ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy428)) (Class.cv (nb068AlphaDummy429)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy427))
            (synCun (Class.cv (nb068AlphaDummy428)) (Class.cv (nb068AlphaDummy429))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy431 f))
            (Class.cv (nb068AlphaDummy432 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy430 f))
            (synCun (Class.cv (nb068AlphaDummy431 f))
              (Class.cv (nb068AlphaDummy432 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_428_ne_435 (nb068_alphaDummy_431_ne_436 f) <|
              TAlphaVar.there nb068_alphaDummy_428_ne_433 (nb068_alphaDummy_431_ne_434 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_429_ne_435 (nb068_alphaDummy_432_ne_436 f) <|
          TAlphaVar.there nb068_alphaDummy_429_ne_433 (nb068_alphaDummy_432_ne_434 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_428_ne_439 (nb068_alphaDummy_431_ne_440 f) <|
      TAlphaVar.there nb068_alphaDummy_428_ne_437 (nb068_alphaDummy_431_ne_438 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy421))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy423 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_429_ne_441 (nb068_alphaDummy_432_ne_442 f) <|
  TAlphaVar.there nb068_alphaDummy_429_ne_437 (nb068_alphaDummy_432_ne_438 f) (TAlphaVar.here _ _ _)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0155`. -/
@[expose]
noncomputable def nb068SplitAlpha0155 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
        ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
        ((nb068AlphaDummy447), (nb068AlphaDummy448 f)),
        ((nb068AlphaDummy445), (nb068AlphaDummy446 f)),
        ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
        ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
        ((nb068AlphaDummy443), (nb068AlphaDummy444 f)),
        ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classEq (Class.cv (nb068AlphaDummy422))
        (synCif (Wff.classMem (Class.cv (nb068AlphaDummy421)) (synCnnc))
          (synCplc (Class.cv (nb068AlphaDummy421)) (synC1c))
          (Class.cv (nb068AlphaDummy421))))
      (Wff.classEq (Class.cv (nb068AlphaDummy424 f))
        (synCif (Wff.classMem (Class.cv (nb068AlphaDummy423 f)) (synCnnc))
          (synCplc (Class.cv (nb068AlphaDummy423 f)) (synC1c))
          (Class.cv (nb068AlphaDummy423 f)))) :=
  (TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy414))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy416 f))).fv) (by decide))
        (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
                (TAlphaWff.ex (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                        (TAlphaVar.there
                          (show (nb068AlphaDummy421) ≠ (nb068AlphaDummy428) from (by
                              unfold nb068AlphaDummy428;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0434) 1))))
                          (show (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy431 f) from (by
                              unfold nb068AlphaDummy431;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0435 f) 1))))
                          (TAlphaVar.there
                            (show (nb068AlphaDummy421) ≠ (nb068AlphaDummy427) from (by
                                unfold nb068AlphaDummy427;
                                with_reducible
                                  exact
                                    (Nat.ne_of_lt
                                      (mem_lt_freshVar (nb068_support_mem_0434) 0))))
                            (show (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy430 f) from (by
                                unfold nb068AlphaDummy430;
                                with_reducible
                                  exact
                                    (Nat.ne_of_lt
                                      (mem_lt_freshVar (nb068_support_mem_0435 f) 0))))
                            (TAlphaVar.there
                              (show (nb068AlphaDummy421) ≠ (nb068AlphaDummy425) from (by
                                  unfold nb068AlphaDummy425;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0432) 0))))
                              (show (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy426 f) from
                                (by
                                  unfold nb068AlphaDummy426;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0433 f) 0))))
                              (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.reflOfClosed
                            [((nb068AlphaDummy429), (nb068AlphaDummy432 f)),
                              ((nb068AlphaDummy428), (nb068AlphaDummy431 f)),
                              ((nb068AlphaDummy427), (nb068AlphaDummy430 f)),
                              ((nb068AlphaDummy425), (nb068AlphaDummy426 f)),
                              ((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
                              ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
                              ((nb068AlphaDummy447), (nb068AlphaDummy448 f)),
                              ((nb068AlphaDummy445), (nb068AlphaDummy446 f)),
                              ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
                              ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
                              ((nb068AlphaDummy443), (nb068AlphaDummy444 f)),
                              ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
                              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                              ((nb068AlphaDummy001), x),
                              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                            (synC1c) (by simp only [fv_syn_c1c])))
                        (TAlphaWff.neg (nb068SplitAlpha0154 x y f)))))))) (TAlphaWff.classMem
              (TAlphaClass.cv (TAlphaVar.there
                  (show (nb068AlphaDummy421) ≠ (nb068AlphaDummy425) from (by
                      unfold nb068AlphaDummy425;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0432) 0))))
                  (show (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy426 f) from (by
                      unfold nb068AlphaDummy426;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0433 f) 0))))
                  (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                [((nb068AlphaDummy425), (nb068AlphaDummy426 f)),
                  ((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
                  ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
                  ((nb068AlphaDummy447), (nb068AlphaDummy448 f)),
                  ((nb068AlphaDummy445), (nb068AlphaDummy446 f)),
                  ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
                  ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
                  ((nb068AlphaDummy443), (nb068AlphaDummy444 f)),
                  ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
                  ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                  ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                  ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                  ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                  ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                  ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                  ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                  ((nb068AlphaDummy001), x),
                  ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
              (TAlphaVar.there (show (nb068AlphaDummy421) ≠ (nb068AlphaDummy425) from (by
                    unfold nb068AlphaDummy425;
                    with_reducible
                      exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0432) 0))))
                (show (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy426 f) from (by
                    unfold nb068AlphaDummy426;
                    with_reducible
                      exact
                        (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0433 f) 0))))
                (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                (TAlphaVar.there (show (nb068AlphaDummy421) ≠ (nb068AlphaDummy425) from
                    (by
                      unfold nb068AlphaDummy425;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0432) 0))))
                  (show (nb068AlphaDummy423 f) ≠ (nb068AlphaDummy426 f) from (by
                      unfold nb068AlphaDummy426;
                      with_reducible
                        exact
                          (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0433 f) 0))))
                  (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                [((nb068AlphaDummy425), (nb068AlphaDummy426 f)),
                  ((nb068AlphaDummy421), (nb068AlphaDummy423 f)),
                  ((nb068AlphaDummy422), (nb068AlphaDummy424 f)),
                  ((nb068AlphaDummy447), (nb068AlphaDummy448 f)),
                  ((nb068AlphaDummy445), (nb068AlphaDummy446 f)),
                  ((nb068AlphaDummy414), (nb068AlphaDummy416 f)),
                  ((nb068AlphaDummy413), (nb068AlphaDummy415 f)),
                  ((nb068AlphaDummy443), (nb068AlphaDummy444 f)),
                  ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
                  ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                  ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                  ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                  ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                  ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                  ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                  ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                  ((nb068AlphaDummy001), x),
                  ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                (synCnnc) (by simp only [fv_syn_cnnc]))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0156`. -/
@[expose]
noncomputable def nb068SplitAlpha0156 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy443), (nb068AlphaDummy444 f)),
        ((nb068AlphaDummy417), (nb068AlphaDummy418 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy443))
          (Class.cab (nb068AlphaDummy413)
            (synWrex (nb068AlphaDummy414) (Class.cv (nb068AlphaDummy408))
              (Wff.classEq (Class.cv (nb068AlphaDummy413))
                (synCun (synCphi (Class.cv (nb068AlphaDummy414))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy443))
            (Class.cab (nb068AlphaDummy413)
              (synWrex (nb068AlphaDummy414) (Class.cv (nb068AlphaDummy408))
                (Wff.classEq (Class.cv (nb068AlphaDummy413))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy414)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy444 f))
          (Class.cab (nb068AlphaDummy415 f)
            (synWrex (nb068AlphaDummy416 f) (Class.cv (nb068AlphaDummy410 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy415 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy416 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy444 f))
            (Class.cab (nb068AlphaDummy415 f)
              (synWrex (nb068AlphaDummy416 f) (Class.cv (nb068AlphaDummy410 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy415 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy416 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_408_ne_414 (nb068_alphaDummy_410_ne_416 f) <|
      TAlphaVar.there nb068_alphaDummy_408_ne_413 (nb068_alphaDummy_410_ne_415 f) <|
      TAlphaVar.there nb068_alphaDummy_408_ne_443 (nb068_alphaDummy_410_ne_444 f) <|
      TAlphaVar.there nb068_alphaDummy_408_ne_417 (nb068_alphaDummy_410_ne_418 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy407))).fv ∪ ((Class.cv
            (nb068AlphaDummy408))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy409 f))).fv ∪ ((Class.cv (nb068AlphaDummy410
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_414_ne_421 (nb068_alphaDummy_416_ne_423 f) <|
          TAlphaVar.there nb068_alphaDummy_414_ne_422 (nb068_alphaDummy_416_ne_424 f) <|
          TAlphaVar.there nb068_alphaDummy_414_ne_447 (nb068_alphaDummy_416_ne_448 f) <|
          TAlphaVar.there nb068_alphaDummy_414_ne_445 (nb068_alphaDummy_416_ne_446 f) <|
          TAlphaVar.here _ _ _)
        (nb068SplitAlpha0155 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0157`. -/
@[expose]
noncomputable def nb068SplitAlpha0157 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy465), (nb068AlphaDummy468 f)),
        ((nb068AlphaDummy464), (nb068AlphaDummy467 f)),
        ((nb068AlphaDummy463), (nb068AlphaDummy466 f)),
        ((nb068AlphaDummy461), (nb068AlphaDummy462 f)),
        ((nb068AlphaDummy457), (nb068AlphaDummy459 f)),
        ((nb068AlphaDummy458), (nb068AlphaDummy460 f)),
        ((nb068AlphaDummy450), (nb068AlphaDummy452 f)),
        ((nb068AlphaDummy449), (nb068AlphaDummy451 f)),
        ((nb068AlphaDummy455), (nb068AlphaDummy456 f)),
        ((nb068AlphaDummy453), (nb068AlphaDummy454 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy464)) (Class.cv (nb068AlphaDummy465)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy463))
            (synCun (Class.cv (nb068AlphaDummy464)) (Class.cv (nb068AlphaDummy465))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy467 f))
            (Class.cv (nb068AlphaDummy468 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy466 f))
            (synCun (Class.cv (nb068AlphaDummy467 f))
              (Class.cv (nb068AlphaDummy468 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_464_ne_471 (nb068_alphaDummy_467_ne_472 f) <|
              TAlphaVar.there nb068_alphaDummy_464_ne_469 (nb068_alphaDummy_467_ne_470 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy457))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy459 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_465_ne_471 (nb068_alphaDummy_468_ne_472 f) <|
          TAlphaVar.there nb068_alphaDummy_465_ne_469 (nb068_alphaDummy_468_ne_470 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy457))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy459 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy457))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy459 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_464_ne_475 (nb068_alphaDummy_467_ne_476 f) <|
      TAlphaVar.there nb068_alphaDummy_464_ne_473 (nb068_alphaDummy_467_ne_474 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy457))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy459 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_465_ne_477 (nb068_alphaDummy_468_ne_478 f) <|
  TAlphaVar.there nb068_alphaDummy_465_ne_473 (nb068_alphaDummy_468_ne_474 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
