/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C068C001Block010

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C068C001Part043`. -/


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

theorem nb068_alphaDummy_407_ne_450 : nb068AlphaDummy407 ≠ nb068AlphaDummy450 := by
  unfold nb068AlphaDummy450
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0490 1)

theorem nb068_alphaDummy_409_ne_452 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy452 f) := by
  unfold nb068AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0492 f) 1)

theorem nb068_alphaDummy_407_ne_449 : nb068AlphaDummy407 ≠ nb068AlphaDummy449 := by
  unfold nb068AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0490 0)

theorem nb068_alphaDummy_409_ne_451 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy451 f) := by
  unfold nb068AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0492 f) 0)

theorem nb068_alphaDummy_407_ne_479 : nb068AlphaDummy407 ≠ nb068AlphaDummy479 := by
  unfold nb068AlphaDummy479
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0494 0)

theorem nb068_alphaDummy_409_ne_480 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy480 f) := by
  unfold nb068AlphaDummy480
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0495 f) 0)

theorem nb068_alphaDummy_407_ne_453 : nb068AlphaDummy407 ≠ nb068AlphaDummy453 := by
  unfold nb068AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0491 0)

theorem nb068_alphaDummy_409_ne_454 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy454 f) := by
  unfold nb068AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0493 f) 0)

theorem nb068_alphaDummy_450_ne_457 : nb068AlphaDummy450 ≠ nb068AlphaDummy457 := by
  unfold nb068AlphaDummy457
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0468 0)

theorem nb068_alphaDummy_452_ne_459 (f : Var) :
    (nb068AlphaDummy452 f) ≠ (nb068AlphaDummy459 f) := by
  unfold nb068AlphaDummy459
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0469 f) 0)

theorem nb068_alphaDummy_450_ne_458 : nb068AlphaDummy450 ≠ nb068AlphaDummy458 := by
  unfold nb068AlphaDummy458
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0468 1)

theorem nb068_alphaDummy_452_ne_460 (f : Var) :
    (nb068AlphaDummy452 f) ≠ (nb068AlphaDummy460 f) := by
  unfold nb068AlphaDummy460
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0469 f) 1)

theorem nb068_alphaDummy_450_ne_483 : nb068AlphaDummy450 ≠ nb068AlphaDummy483 := by
  unfold nb068AlphaDummy483
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0498 0)

theorem nb068_alphaDummy_452_ne_484 (f : Var) :
    (nb068AlphaDummy452 f) ≠ (nb068AlphaDummy484 f) := by
  unfold nb068AlphaDummy484
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0499 f) 0)

theorem nb068_alphaDummy_450_ne_481 : nb068AlphaDummy450 ≠ nb068AlphaDummy481 := by
  unfold nb068AlphaDummy481
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0496 0)

theorem nb068_alphaDummy_452_ne_482 (f : Var) :
    (nb068AlphaDummy452 f) ≠ (nb068AlphaDummy482 f) := by
  unfold nb068AlphaDummy482
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0497 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0108`. -/
@[expose]
noncomputable def nb068SplitAlpha0108 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy450), (nb068AlphaDummy452 f)),
        ((nb068AlphaDummy449), (nb068AlphaDummy451 f)),
        ((nb068AlphaDummy479), (nb068AlphaDummy480 f)),
        ((nb068AlphaDummy453), (nb068AlphaDummy454 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy450))
            (Class.cv (nb068AlphaDummy407))) (Wff.classEq (Class.cv (nb068AlphaDummy449))
            (synCun (synCphi (Class.cv (nb068AlphaDummy450))) (synCsn (synC0c))))))
      (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy452 f))
            (Class.cv (nb068AlphaDummy409 f)))
          (Wff.classEq (Class.cv (nb068AlphaDummy451 f))
            (synCun (synCphi (Class.cv (nb068AlphaDummy452 f))) (synCsn (synC0c)))))) :=
  TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_407_ne_450 (nb068_alphaDummy_409_ne_452 f) <|
      TAlphaVar.there nb068_alphaDummy_407_ne_449 (nb068_alphaDummy_409_ne_451 f) <|
      TAlphaVar.there nb068_alphaDummy_407_ne_479 (nb068_alphaDummy_409_ne_480 f) <|
      TAlphaVar.there nb068_alphaDummy_407_ne_453 (nb068_alphaDummy_409_ne_454 f) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb068AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy408))).fv ∪ ((Class.cv
            (nb068AlphaDummy407))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy410 f))).fv ∪ ((Class.cv (nb068AlphaDummy409
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_450_ne_457 (nb068_alphaDummy_452_ne_459 f) <|
          TAlphaVar.there nb068_alphaDummy_450_ne_458 (nb068_alphaDummy_452_ne_460 f) <|
          TAlphaVar.there nb068_alphaDummy_450_ne_483 (nb068_alphaDummy_452_ne_484 f) <|
          TAlphaVar.there nb068_alphaDummy_450_ne_481 (nb068_alphaDummy_452_ne_482 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy450))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy452 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb068SplitAlpha0107 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0109`. -/
@[expose]
noncomputable def nb068SplitAlpha0109 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy147), (nb068AlphaDummy150 f)),
        ((nb068AlphaDummy146), (nb068AlphaDummy149 f)),
        ((nb068AlphaDummy145), (nb068AlphaDummy148 f)),
        ((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
        ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
        ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
        ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
        ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
        ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0110`. -/
@[expose]
noncomputable def nb068SplitAlpha0110 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
        ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
        ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
        ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
        ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
        ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy143))
              (synCplc (Class.cv (nb068AlphaDummy139)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy139)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy143)) (Class.cv (nb068AlphaDummy139)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy139)) (synCnnc)))))
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy144 f))
              (synCplc (Class.cv (nb068AlphaDummy141 f)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy141 f)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy144 f))
            (Class.cv (nb068AlphaDummy141 f)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy141 f)) (synCnnc))))) :=
  (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
            (TAlphaWff.ex (TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy146) from (by
                          unfold nb068AlphaDummy146;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0136) 1))))
                      (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy149 f) from (by
                          unfold nb068AlphaDummy149;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0137 f) 1))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy145) from (by
                            unfold nb068AlphaDummy145;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0136) 0))))
                        (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy148 f) from (by
                            unfold nb068AlphaDummy148;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0137 f) 0))))
                        (TAlphaVar.there
                          (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                              unfold nb068AlphaDummy143;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0134) 0))))
                          (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                              unfold nb068AlphaDummy144;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
                          (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.reflOfClosed
                        [((nb068AlphaDummy147), (nb068AlphaDummy150 f)),
                          ((nb068AlphaDummy146), (nb068AlphaDummy149 f)),
                          ((nb068AlphaDummy145), (nb068AlphaDummy148 f)),
                          ((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
                          ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
                          ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
                          ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
                          ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
                          ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
                          ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
                          ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
                          ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
                          ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
                          ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                          ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                          ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                          ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synC1c) (by simp only [fv_syn_c1c])))
                    (TAlphaWff.neg (nb068SplitAlpha0109 x y f)))))))) (TAlphaWff.classMem
          (TAlphaClass.cv (TAlphaVar.there
              (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                  unfold nb068AlphaDummy143;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
              (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                  unfold nb068AlphaDummy144;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
              ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
              ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
              ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
              ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
              ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
              ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
              ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
              ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
              ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
          (TAlphaVar.there (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                unfold nb068AlphaDummy143;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
            (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                unfold nb068AlphaDummy144;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
            (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
            (TAlphaVar.there (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                  unfold nb068AlphaDummy143;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
              (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                  unfold nb068AlphaDummy144;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
              ((nb068AlphaDummy139), (nb068AlphaDummy141 f)),
              ((nb068AlphaDummy140), (nb068AlphaDummy142 f)),
              ((nb068AlphaDummy132), (nb068AlphaDummy134 f)),
              ((nb068AlphaDummy131), (nb068AlphaDummy133 f)),
              ((nb068AlphaDummy137), (nb068AlphaDummy138 f)),
              ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
              ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
              ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
              ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part044`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0111`. -/
@[expose]
noncomputable def nb068SplitAlpha0111 (x : Var) (y : Var) (f : Var) :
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
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0112`. -/
@[expose]
noncomputable def nb068SplitAlpha0112 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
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
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy143))
              (synCplc (Class.cv (nb068AlphaDummy139)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy139)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy143)) (Class.cv (nb068AlphaDummy139)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy139)) (synCnnc)))))
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy144 f))
              (synCplc (Class.cv (nb068AlphaDummy141 f)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy141 f)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy144 f))
            (Class.cv (nb068AlphaDummy141 f)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy141 f)) (synCnnc))))) :=
  (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
            (TAlphaWff.ex (TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy146) from (by
                          unfold nb068AlphaDummy146;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0136) 1))))
                      (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy149 f) from (by
                          unfold nb068AlphaDummy149;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0137 f) 1))))
                      (TAlphaVar.there
                        (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy145) from (by
                            unfold nb068AlphaDummy145;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0136) 0))))
                        (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy148 f) from (by
                            unfold nb068AlphaDummy148;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0137 f) 0))))
                        (TAlphaVar.there
                          (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                              unfold nb068AlphaDummy143;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0134) 0))))
                          (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                              unfold nb068AlphaDummy144;
                              with_reducible
                                exact
                                  (Nat.ne_of_lt
                                    (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
                          (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.reflOfClosed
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
                          ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                          ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                          ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                          ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synC1c) (by simp only [fv_syn_c1c])))
                    (TAlphaWff.neg (nb068SplitAlpha0111 x y f)))))))) (TAlphaWff.classMem
          (TAlphaClass.cv (TAlphaVar.there
              (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                  unfold nb068AlphaDummy143;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
              (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                  unfold nb068AlphaDummy144;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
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
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
          (TAlphaVar.there (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                unfold nb068AlphaDummy143;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
            (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                unfold nb068AlphaDummy144;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
            (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
            (TAlphaVar.there (show (nb068AlphaDummy139) ≠ (nb068AlphaDummy143) from (by
                  unfold nb068AlphaDummy143;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0134) 0))))
              (show (nb068AlphaDummy141 f) ≠ (nb068AlphaDummy144 f) from (by
                  unfold nb068AlphaDummy144;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0135 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy143), (nb068AlphaDummy144 f)),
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
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0113`. -/
@[expose]
noncomputable def nb068SplitAlpha0113 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy161), (nb068AlphaDummy162 f)),
        ((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classMem (Class.cv (nb068AlphaDummy161)) (Class.cab (nb068AlphaDummy131)
          (synWrex (nb068AlphaDummy132) (Class.cv (nb068AlphaDummy126))
            (Wff.classEq (Class.cv (nb068AlphaDummy131))
              (synCun (synCphi (Class.cv (nb068AlphaDummy132))) (synCsn (synC0c)))))))
      (Wff.classMem (Class.cv (nb068AlphaDummy162 f)) (Class.cab (nb068AlphaDummy133 f)
          (synWrex (nb068AlphaDummy134 f) (Class.cv (nb068AlphaDummy128 f))
            (Wff.classEq (Class.cv (nb068AlphaDummy133 f))
              (synCun (synCphi (Class.cv (nb068AlphaDummy134 f)))
                (synCsn (synC0c))))))) :=
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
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
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_132_ne_139 (nb068_alphaDummy_134_ne_141 f) <|
          TAlphaVar.there nb068_alphaDummy_132_ne_140 (nb068_alphaDummy_134_ne_142 f) <|
          TAlphaVar.there nb068_alphaDummy_132_ne_165 (nb068_alphaDummy_134_ne_166 f) <|
          TAlphaVar.there nb068_alphaDummy_132_ne_163 (nb068_alphaDummy_134_ne_164 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy132))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy134 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb068SplitAlpha0112 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0114`. -/
@[expose]
noncomputable def nb068SplitAlpha0114 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy135), (nb068AlphaDummy136 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy135)) (synCcompl
            (Class.cab (nb068AlphaDummy131)
              (synWrex (nb068AlphaDummy132) (Class.cv (nb068AlphaDummy125))
                (Wff.classEq (Class.cv (nb068AlphaDummy131))
                  (synCphi (Class.cv (nb068AlphaDummy132)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy135)) (synCcompl
              (Class.cab (nb068AlphaDummy131)
                (synWrex (nb068AlphaDummy132) (Class.cv (nb068AlphaDummy126))
                  (Wff.classEq (Class.cv (nb068AlphaDummy131))
                    (synCun (synCphi (Class.cv (nb068AlphaDummy132)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy136 f)) (synCcompl
            (Class.cab (nb068AlphaDummy133 f)
              (synWrex (nb068AlphaDummy134 f) (Class.cv (nb068AlphaDummy127 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy133 f))
                  (synCphi (Class.cv (nb068AlphaDummy134 f)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy136 f)) (synCcompl
              (Class.cab (nb068AlphaDummy133 f)
                (synWrex (nb068AlphaDummy134 f) (Class.cv (nb068AlphaDummy128 f))
                  (Wff.classEq (Class.cv (nb068AlphaDummy133 f))
                    (synCun (synCphi (Class.cv (nb068AlphaDummy134 f)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_125_ne_132 (nb068_alphaDummy_127_ne_134 f) <|
          TAlphaVar.there nb068_alphaDummy_125_ne_131 (nb068_alphaDummy_127_ne_133 f) <|
          TAlphaVar.there nb068_alphaDummy_125_ne_137 (nb068_alphaDummy_127_ne_138 f) <|
          TAlphaVar.there nb068_alphaDummy_125_ne_135 (nb068_alphaDummy_127_ne_136 f) <|
          TAlphaVar.there (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv) (by decide))
            (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy125))).fv ∪ ((Class.cv
                (nb068AlphaDummy126))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy127 f))).fv ∪ ((Class.cv
                (nb068AlphaDummy128 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_132_ne_139 (nb068_alphaDummy_134_ne_141 f) <|
          TAlphaVar.there nb068_alphaDummy_132_ne_140 (nb068_alphaDummy_134_ne_142 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy132))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy134 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb068SplitAlpha0110 x y f)) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf (nb068SplitAlpha0113 x y f)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part045`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0115`. -/
@[expose]
noncomputable def nb068SplitAlpha0115 (x : Var) (y : Var) (f : Var) :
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
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0116`. -/
@[expose]
noncomputable def nb068SplitAlpha0116 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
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
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy179))
              (synCplc (Class.cv (nb068AlphaDummy175)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy179)) (Class.cv (nb068AlphaDummy175)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc)))))
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy180 f))
              (synCplc (Class.cv (nb068AlphaDummy177 f)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy180 f))
            (Class.cv (nb068AlphaDummy177 f)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc))))) :=
  (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
            (TAlphaWff.ex (TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy182) from (by
                          unfold nb068AlphaDummy182;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0174) 1))))
                      (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy185 f) from (by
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
                                  (mem_lt_freshVar (nb068_support_mem_0174) 0))))
                        (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy184 f) from (by
                            unfold nb068AlphaDummy184;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0175 f) 0))))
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
                          (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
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
                          ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                          ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                          ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                          ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synC1c) (by simp only [fv_syn_c1c])))
                    (TAlphaWff.neg (nb068SplitAlpha0115 x y f)))))))) (TAlphaWff.classMem
          (TAlphaClass.cv (TAlphaVar.there
              (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                  unfold nb068AlphaDummy179;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                  unfold nb068AlphaDummy180;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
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
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
          (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                unfold nb068AlphaDummy179;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
            (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                unfold nb068AlphaDummy180;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
            (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
            (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                  unfold nb068AlphaDummy179;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                  unfold nb068AlphaDummy180;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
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
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0117`. -/
@[expose]
noncomputable def nb068SplitAlpha0117 (x : Var) (y : Var) (f : Var) :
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
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0118`. -/
@[expose]
noncomputable def nb068SplitAlpha0118 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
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
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy179))
              (synCplc (Class.cv (nb068AlphaDummy175)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy179)) (Class.cv (nb068AlphaDummy175)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy175)) (synCnnc)))))
      (Wff.imp (Wff.neg (synWa (Wff.classMem (Class.cv (nb068AlphaDummy180 f))
              (synCplc (Class.cv (nb068AlphaDummy177 f)) (synC1c)))
            (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc)))) (synWa
          (Wff.classMem (Class.cv (nb068AlphaDummy180 f))
            (Class.cv (nb068AlphaDummy177 f)))
          (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy177 f)) (synCnnc))))) :=
  (TAlphaWff.imp (TAlphaWff.neg (TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cab
            (TAlphaWff.ex (TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy182) from (by
                          unfold nb068AlphaDummy182;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0174) 1))))
                      (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy185 f) from (by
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
                                  (mem_lt_freshVar (nb068_support_mem_0174) 0))))
                        (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy184 f) from (by
                            unfold nb068AlphaDummy184;
                            with_reducible
                              exact
                                (Nat.ne_of_lt
                                  (mem_lt_freshVar (nb068_support_mem_0175 f) 0))))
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
                          (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex (TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                      (TAlphaClass.reflOfClosed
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
                          ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
                          ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
                          ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
                          ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                          ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                          ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                          ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                          ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                          ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                          ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                          ((nb068AlphaDummy001), x),
                          ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                        (synC1c) (by simp only [fv_syn_c1c])))
                    (TAlphaWff.neg (nb068SplitAlpha0117 x y f)))))))) (TAlphaWff.classMem
          (TAlphaClass.cv (TAlphaVar.there
              (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                  unfold nb068AlphaDummy179;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                  unfold nb068AlphaDummy180;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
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
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
          (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                unfold nb068AlphaDummy179;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
            (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                unfold nb068AlphaDummy180;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
            (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
            (TAlphaVar.there (show (nb068AlphaDummy175) ≠ (nb068AlphaDummy179) from (by
                  unfold nb068AlphaDummy179;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0172) 0))))
              (show (nb068AlphaDummy177 f) ≠ (nb068AlphaDummy180 f) from (by
                  unfold nb068AlphaDummy180;
                  with_reducible
                    exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0173 f) 0))))
              (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
            [((nb068AlphaDummy179), (nb068AlphaDummy180 f)),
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
              ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
              ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
              ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
              ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
              ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
              ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
              ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
              ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
              ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
              ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
              ((nb068AlphaDummy001), x),
              ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
            (synCnnc) (by simp only [fv_syn_cnnc]))))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part046`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0119`. -/
@[expose]
noncomputable def nb068SplitAlpha0119 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy168), (nb068AlphaDummy170 f)),
        ((nb068AlphaDummy167), (nb068AlphaDummy169 f)),
        ((nb068AlphaDummy197), (nb068AlphaDummy198 f)),
        ((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy168))
          (Class.cv (nb068AlphaDummy125))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy167))
            (synCun (synCphi (Class.cv (nb068AlphaDummy168))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy170 f))
          (Class.cv (nb068AlphaDummy127 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
            (synCun (synCphi (Class.cv (nb068AlphaDummy170 f))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_125_ne_168 (nb068_alphaDummy_127_ne_170 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_167 (nb068_alphaDummy_127_ne_169 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_197 (nb068_alphaDummy_127_ne_198 f) <|
      TAlphaVar.there nb068_alphaDummy_125_ne_171 (nb068_alphaDummy_127_ne_172 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy000))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy126))).fv ∪ ((Class.cv
            (nb068AlphaDummy125))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy128 f))).fv ∪ ((Class.cv (nb068AlphaDummy127
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_168_ne_175 (nb068_alphaDummy_170_ne_177 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_176 (nb068_alphaDummy_170_ne_178 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_201 (nb068_alphaDummy_170_ne_202 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_199 (nb068_alphaDummy_170_ne_200 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy168))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy170 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb068SplitAlpha0118 x y f)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0120`. -/
@[expose]
noncomputable def nb068SplitAlpha0120 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy171), (nb068AlphaDummy172 f)),
        ((nb068AlphaDummy126), (nb068AlphaDummy128 f)),
        ((nb068AlphaDummy125), (nb068AlphaDummy127 f)),
        ((nb068AlphaDummy129), (nb068AlphaDummy130 f)),
        ((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy171)) (synCcompl
            (Class.cab (nb068AlphaDummy167)
              (synWrex (nb068AlphaDummy168) (Class.cv (nb068AlphaDummy126))
                (Wff.classEq (Class.cv (nb068AlphaDummy167))
                  (synCphi (Class.cv (nb068AlphaDummy168)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy171)) (synCcompl
              (Class.cab (nb068AlphaDummy167)
                (synWrex (nb068AlphaDummy168) (Class.cv (nb068AlphaDummy125))
                  (Wff.classEq (Class.cv (nb068AlphaDummy167))
                    (synCun (synCphi (Class.cv (nb068AlphaDummy168)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy172 f)) (synCcompl
            (Class.cab (nb068AlphaDummy169 f)
              (synWrex (nb068AlphaDummy170 f) (Class.cv (nb068AlphaDummy128 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                  (synCphi (Class.cv (nb068AlphaDummy170 f)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy172 f)) (synCcompl
              (Class.cab (nb068AlphaDummy169 f)
                (synWrex (nb068AlphaDummy170 f) (Class.cv (nb068AlphaDummy127 f))
                  (Wff.classEq (Class.cv (nb068AlphaDummy169 f))
                    (synCun (synCphi (Class.cv (nb068AlphaDummy170 f)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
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
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_168_ne_175 (nb068_alphaDummy_170_ne_177 f) <|
          TAlphaVar.there nb068_alphaDummy_168_ne_176 (nb068_alphaDummy_170_ne_178 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy168))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy170 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab (nb068SplitAlpha0116 x y f)) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0119 x y f)))

theorem nb068_alphaDummy_408_ne_450 : nb068AlphaDummy408 ≠ nb068AlphaDummy450 := by
  unfold nb068AlphaDummy450
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0462 1)

theorem nb068_alphaDummy_410_ne_452 (f : Var) :
    (nb068AlphaDummy410 f) ≠ (nb068AlphaDummy452 f) := by
  unfold nb068AlphaDummy452
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0464 f) 1)

theorem nb068_alphaDummy_408_ne_449 : nb068AlphaDummy408 ≠ nb068AlphaDummy449 := by
  unfold nb068AlphaDummy449
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0462 0)

theorem nb068_alphaDummy_410_ne_451 (f : Var) :
    (nb068AlphaDummy410 f) ≠ (nb068AlphaDummy451 f) := by
  unfold nb068AlphaDummy451
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0464 f) 0)

theorem nb068_alphaDummy_408_ne_455 : nb068AlphaDummy408 ≠ nb068AlphaDummy455 := by
  unfold nb068AlphaDummy455
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0466 0)

theorem nb068_alphaDummy_410_ne_456 (f : Var) :
    (nb068AlphaDummy410 f) ≠ (nb068AlphaDummy456 f) := by
  unfold nb068AlphaDummy456
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0467 f) 0)

theorem nb068_alphaDummy_408_ne_453 : nb068AlphaDummy408 ≠ nb068AlphaDummy453 := by
  unfold nb068AlphaDummy453
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0463 0)

theorem nb068_alphaDummy_410_ne_454 (f : Var) :
    (nb068AlphaDummy410 f) ≠ (nb068AlphaDummy454 f) := by
  unfold nb068AlphaDummy454
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0465 f) 0)

theorem nb068_alphaDummy_000_ne_408 : nb068AlphaDummy000 ≠ nb068AlphaDummy408 := by
  unfold nb068AlphaDummy408
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0510 1)

theorem nb068_alphaDummy_f_ne_410 (f : Var) : f ≠ (nb068AlphaDummy410 f) := by
  unfold nb068AlphaDummy410
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0511 f) 1)

theorem nb068_alphaDummy_000_ne_407 : nb068AlphaDummy000 ≠ nb068AlphaDummy407 := by
  unfold nb068AlphaDummy407
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0510 0)

theorem nb068_alphaDummy_f_ne_409 (f : Var) : f ≠ (nb068AlphaDummy409 f) := by
  unfold nb068AlphaDummy409
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0511 f) 0)

theorem nb068_alphaDummy_000_ne_411 : nb068AlphaDummy000 ≠ nb068AlphaDummy411 := by
  unfold nb068AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0508 0)

theorem nb068_alphaDummy_f_ne_412 (f : Var) : f ≠ (nb068AlphaDummy412 f) := by
  unfold nb068AlphaDummy412
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0509 f) 0)

theorem nb068_alphaDummy_000_ne_329 : nb068AlphaDummy000 ≠ nb068AlphaDummy329 := by
  unfold nb068AlphaDummy329
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0504 2)

theorem nb068_alphaDummy_f_ne_332 (f : Var) : f ≠ (nb068AlphaDummy332 f) := by
  unfold nb068AlphaDummy332
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0506 f) 2)

theorem nb068_alphaDummy_000_ne_328 : nb068AlphaDummy000 ≠ nb068AlphaDummy328 := by
  unfold nb068AlphaDummy328
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0504 1)

theorem nb068_alphaDummy_f_ne_331 (f : Var) : f ≠ (nb068AlphaDummy331 f) := by
  unfold nb068AlphaDummy331
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0506 f) 1)

theorem nb068_alphaDummy_000_ne_327 : nb068AlphaDummy000 ≠ nb068AlphaDummy327 := by
  unfold nb068AlphaDummy327
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0504 0)

theorem nb068_alphaDummy_f_ne_330 (f : Var) : f ≠ (nb068AlphaDummy330 f) := by
  unfold nb068AlphaDummy330
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0506 f) 0)

theorem nb068_alphaDummy_000_ne_333 : nb068AlphaDummy000 ≠ nb068AlphaDummy333 := by
  unfold nb068AlphaDummy333
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0505 0)

theorem nb068_alphaDummy_f_ne_334 (f : Var) : f ≠ (nb068AlphaDummy334 f) := by
  unfold nb068AlphaDummy334
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0507 f) 0)

theorem nb068_alphaDummy_000_ne_325 : nb068AlphaDummy000 ≠ nb068AlphaDummy325 := by
  unfold nb068AlphaDummy325
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0502 0)

theorem nb068_alphaDummy_f_ne_326 (f : Var) : f ≠ (nb068AlphaDummy326 f) := by
  unfold nb068AlphaDummy326
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0503 f) 0)

theorem nb068_alphaDummy_000_ne_323 : nb068AlphaDummy000 ≠ nb068AlphaDummy323 := by
  unfold nb068AlphaDummy323
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0500 0)

theorem nb068_alphaDummy_f_ne_324 (f : Var) : f ≠ (nb068AlphaDummy324 f) := by
  unfold nb068AlphaDummy324
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0501 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0121`. -/
@[expose]
noncomputable def nb068SplitAlpha0121 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.classMem
        (synCop (Class.cv (nb068AlphaDummy408)) (Class.cv (nb068AlphaDummy407)))
        (synCcnv (Class.cv (nb068AlphaDummy000))))
      (Wff.classMem (synCop (Class.cv (nb068AlphaDummy410 f))
          (Class.cv (nb068AlphaDummy409 f))) (synCcnv (Class.cv f))) :=
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_408_ne_450 (nb068_alphaDummy_410_ne_452 f) <|
              TAlphaVar.there nb068_alphaDummy_408_ne_449 (nb068_alphaDummy_410_ne_451 f) <|
              TAlphaVar.there nb068_alphaDummy_408_ne_455 (nb068_alphaDummy_410_ne_456 f) <|
              TAlphaVar.there nb068_alphaDummy_408_ne_453 (nb068_alphaDummy_410_ne_454 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy408))).fv ∪ ((Class.cv
                    (nb068AlphaDummy407))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy410 f))).fv ∪ ((Class.cv
                    (nb068AlphaDummy409 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_450_ne_457 (nb068_alphaDummy_452_ne_459 f) <|
              TAlphaVar.there nb068_alphaDummy_450_ne_458 (nb068_alphaDummy_452_ne_460 f) <|
              TAlphaVar.here _ _ _)
            (nb068SplitAlpha0105 x y f)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.all (nb068SplitAlpha0108 x y f))) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_126_ne_129)
            (Ne.symm (nb068_alphaDummy_128_ne_130 f)) <| TAlphaVar.there
            (Ne.symm nb068_alphaDummy_125_ne_129) (Ne.symm (nb068_alphaDummy_127_ne_130 f)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.neg (nb068SplitAlpha0114 x y f)) <| TAlphaWff.classMem
    (TAlphaClass.cab (TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0120 x y f)))) <|
  TAlphaClass.cv <| TAlphaVar.there nb068_alphaDummy_000_ne_126 (nb068_alphaDummy_f_ne_128 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_125 (nb068_alphaDummy_f_ne_127 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_129 (nb068_alphaDummy_f_ne_130 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_408 (nb068_alphaDummy_f_ne_410 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_407 (nb068_alphaDummy_f_ne_409 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_411 (nb068_alphaDummy_f_ne_412 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_329 (nb068_alphaDummy_f_ne_332 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_328 (nb068_alphaDummy_f_ne_331 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_327 (nb068_alphaDummy_f_ne_330 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_333 (nb068_alphaDummy_f_ne_334 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_325 (nb068_alphaDummy_f_ne_326 f) <|
  TAlphaVar.there nb068_alphaDummy_000_ne_323 (nb068_alphaDummy_f_ne_324 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_408_ne_411 : nb068AlphaDummy408 ≠ nb068AlphaDummy411 := by
  unfold nb068AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0422 0)

theorem nb068_alphaDummy_410_ne_412 (f : Var) :
    (nb068AlphaDummy410 f) ≠ (nb068AlphaDummy412 f) := by
  unfold nb068AlphaDummy412
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0423 f) 0)

theorem nb068_alphaDummy_407_ne_411 : nb068AlphaDummy407 ≠ nb068AlphaDummy411 := by
  unfold nb068AlphaDummy411
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0420 0)

theorem nb068_alphaDummy_409_ne_412 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy412 f) := by
  unfold nb068AlphaDummy412
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0421 f) 0)

theorem nb068_alphaDummy_407_ne_414 : nb068AlphaDummy407 ≠ nb068AlphaDummy414 := by
  unfold nb068AlphaDummy414
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0424 1)

theorem nb068_alphaDummy_409_ne_416 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy416 f) := by
  unfold nb068AlphaDummy416
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0426 f) 1)

theorem nb068_alphaDummy_407_ne_413 : nb068AlphaDummy407 ≠ nb068AlphaDummy413 := by
  unfold nb068AlphaDummy413
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0424 0)

theorem nb068_alphaDummy_409_ne_415 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy415 f) := by
  unfold nb068AlphaDummy415
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0426 f) 0)

theorem nb068_alphaDummy_407_ne_419 : nb068AlphaDummy407 ≠ nb068AlphaDummy419 := by
  unfold nb068AlphaDummy419
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0428 0)

theorem nb068_alphaDummy_409_ne_420 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy420 f) := by
  unfold nb068AlphaDummy420
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0429 f) 0)

theorem nb068_alphaDummy_407_ne_417 : nb068AlphaDummy407 ≠ nb068AlphaDummy417 := by
  unfold nb068AlphaDummy417
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0425 0)

theorem nb068_alphaDummy_409_ne_418 (f : Var) :
    (nb068AlphaDummy409 f) ≠ (nb068AlphaDummy418 f) := by
  unfold nb068AlphaDummy418
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0427 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0122`. -/
@[expose]
noncomputable def nb068SplitAlpha0122 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy408), (nb068AlphaDummy410 f)),
        ((nb068AlphaDummy407), (nb068AlphaDummy409 f)),
        ((nb068AlphaDummy411), (nb068AlphaDummy412 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq (Class.cv (nb068AlphaDummy411))
          (synCop (Class.cv (nb068AlphaDummy407)) (Class.cv (nb068AlphaDummy408))))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy408))
            (synCcnv (Class.cv (nb068AlphaDummy000))) (Class.cv (nb068AlphaDummy407)))))
      (Wff.imp (Wff.classEq (Class.cv (nb068AlphaDummy412 f))
          (synCop (Class.cv (nb068AlphaDummy409 f)) (Class.cv (nb068AlphaDummy410 f))))
        (Wff.neg (synWbr (Class.cv (nb068AlphaDummy410 f)) (synCcnv (Class.cv f))
            (Class.cv (nb068AlphaDummy409 f))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb068_alphaDummy_408_ne_411)
            (Ne.symm (nb068_alphaDummy_410_ne_412 f)) <| TAlphaVar.there
            (Ne.symm nb068_alphaDummy_407_ne_411) (Ne.symm (nb068_alphaDummy_409_ne_412 f)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_407_ne_414 (nb068_alphaDummy_409_ne_416 f) <|
              TAlphaVar.there nb068_alphaDummy_407_ne_413 (nb068_alphaDummy_409_ne_415 f) <|
              TAlphaVar.there nb068_alphaDummy_407_ne_419 (nb068_alphaDummy_409_ne_420 f) <|
              TAlphaVar.there nb068_alphaDummy_407_ne_417 (nb068_alphaDummy_409_ne_418 f) <|
              TAlphaVar.there
                (freshVar_injective (((synCcnv (Class.cv (nb068AlphaDummy000)))).fv) (by decide))
                (freshVar_injective (((synCcnv (Class.cv f))).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy407))).fv ∪ ((Class.cv
                    (nb068AlphaDummy408))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy409 f))).fv ∪ ((Class.cv
                    (nb068AlphaDummy410 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_414_ne_421 (nb068_alphaDummy_416_ne_423 f) <|
              TAlphaVar.there nb068_alphaDummy_414_ne_422 (nb068_alphaDummy_416_ne_424 f) <|
              TAlphaVar.here _ _ _)
            (nb068SplitAlpha0100 x y f)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb068SplitAlpha0103 x y f))) <|
  TAlphaWff.neg (nb068SplitAlpha0121 x y f)

theorem nb068_alphaDummy_500_ne_507 : nb068AlphaDummy500 ≠ nb068AlphaDummy507 := by
  unfold nb068AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0526 0)

theorem nb068_alphaDummy_503_ne_508 (f : Var) :
    (nb068AlphaDummy503 f) ≠ (nb068AlphaDummy508 f) := by
  unfold nb068AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0527 f) 0)

theorem nb068_alphaDummy_500_ne_505 : nb068AlphaDummy500 ≠ nb068AlphaDummy505 := by
  unfold nb068AlphaDummy505
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0524 0)

theorem nb068_alphaDummy_503_ne_506 (f : Var) :
    (nb068AlphaDummy503 f) ≠ (nb068AlphaDummy506 f) := by
  unfold nb068AlphaDummy506
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0525 f) 0)

theorem nb068_alphaDummy_501_ne_507 : nb068AlphaDummy501 ≠ nb068AlphaDummy507 := by
  unfold nb068AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0530 0)

theorem nb068_alphaDummy_504_ne_508 (f : Var) :
    (nb068AlphaDummy504 f) ≠ (nb068AlphaDummy508 f) := by
  unfold nb068AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0531 f) 0)

theorem nb068_alphaDummy_501_ne_505 : nb068AlphaDummy501 ≠ nb068AlphaDummy505 := by
  unfold nb068AlphaDummy505
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0528 0)

theorem nb068_alphaDummy_504_ne_506 (f : Var) :
    (nb068AlphaDummy504 f) ≠ (nb068AlphaDummy506 f) := by
  unfold nb068AlphaDummy506
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0529 f) 0)

theorem nb068_alphaDummy_500_ne_511 : nb068AlphaDummy500 ≠ nb068AlphaDummy511 := by
  unfold nb068AlphaDummy511
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0534 0)

theorem nb068_alphaDummy_503_ne_512 (f : Var) :
    (nb068AlphaDummy503 f) ≠ (nb068AlphaDummy512 f) := by
  unfold nb068AlphaDummy512
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0535 f) 0)

theorem nb068_alphaDummy_500_ne_509 : nb068AlphaDummy500 ≠ nb068AlphaDummy509 := by
  unfold nb068AlphaDummy509
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0532 0)

theorem nb068_alphaDummy_503_ne_510 (f : Var) :
    (nb068AlphaDummy503 f) ≠ (nb068AlphaDummy510 f) := by
  unfold nb068AlphaDummy510
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0533 f) 0)

theorem nb068_alphaDummy_501_ne_513 : nb068AlphaDummy501 ≠ nb068AlphaDummy513 := by
  unfold nb068AlphaDummy513
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0538 0)

theorem nb068_alphaDummy_504_ne_514 (f : Var) :
    (nb068AlphaDummy504 f) ≠ (nb068AlphaDummy514 f) := by
  unfold nb068AlphaDummy514
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0539 f) 0)

theorem nb068_alphaDummy_501_ne_509 : nb068AlphaDummy501 ≠ nb068AlphaDummy509 := by
  unfold nb068AlphaDummy509
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0536 0)

theorem nb068_alphaDummy_504_ne_510 (f : Var) :
    (nb068AlphaDummy504 f) ≠ (nb068AlphaDummy510 f) := by
  unfold nb068AlphaDummy510
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0537 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0123`. -/
@[expose]
noncomputable def nb068SplitAlpha0123 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy501), (nb068AlphaDummy504 f)),
        ((nb068AlphaDummy500), (nb068AlphaDummy503 f)),
        ((nb068AlphaDummy499), (nb068AlphaDummy502 f)),
        ((nb068AlphaDummy497), (nb068AlphaDummy498 f)),
        ((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
        ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
        ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
        ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
        ((nb068AlphaDummy491), (nb068AlphaDummy492 f)),
        ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy500)) (Class.cv (nb068AlphaDummy501)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy499))
            (synCun (Class.cv (nb068AlphaDummy500)) (Class.cv (nb068AlphaDummy501))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy503 f))
            (Class.cv (nb068AlphaDummy504 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy502 f))
            (synCun (Class.cv (nb068AlphaDummy503 f))
              (Class.cv (nb068AlphaDummy504 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_500_ne_507 (nb068_alphaDummy_503_ne_508 f) <|
              TAlphaVar.there nb068_alphaDummy_500_ne_505 (nb068_alphaDummy_503_ne_506 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_501_ne_507 (nb068_alphaDummy_504_ne_508 f) <|
          TAlphaVar.there nb068_alphaDummy_501_ne_505 (nb068_alphaDummy_504_ne_506 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_500_ne_511 (nb068_alphaDummy_503_ne_512 f) <|
      TAlphaVar.there nb068_alphaDummy_500_ne_509 (nb068_alphaDummy_503_ne_510 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_501_ne_513 (nb068_alphaDummy_504_ne_514 f) <|
  TAlphaVar.there nb068_alphaDummy_501_ne_509 (nb068_alphaDummy_504_ne_510 f) (TAlphaVar.here _ _ _)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C068C001Part047`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0124`. -/
@[expose]
noncomputable def nb068SplitAlpha0124 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
        ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
        ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
        ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
        ((nb068AlphaDummy491), (nb068AlphaDummy492 f)),
        ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy493))
          (Class.cv (nb068AlphaDummy486))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy494))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy493)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy493)) (synC1c))
              (Class.cv (nb068AlphaDummy493))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy495 f))
          (Class.cv (nb068AlphaDummy488 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy496 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy495 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy495 f)) (synC1c))
              (Class.cv (nb068AlphaDummy495 f)))))) :=
  (TAlphaWff.imp (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
        (TAlphaVar.there (show (nb068AlphaDummy486) ≠ (nb068AlphaDummy493) from (by
              unfold nb068AlphaDummy493;
              with_reducible
                exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0518) 0))))
          (show (nb068AlphaDummy488 f) ≠ (nb068AlphaDummy495 f) from (by
              unfold nb068AlphaDummy495;
              with_reducible
                exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0519 f) 0))))
          (TAlphaVar.there (show (nb068AlphaDummy486) ≠ (nb068AlphaDummy494) from (by
                unfold nb068AlphaDummy494;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0518) 1))))
            (show (nb068AlphaDummy488 f) ≠ (nb068AlphaDummy496 f) from (by
                unfold nb068AlphaDummy496;
                with_reducible
                  exact (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0519 f) 1))))
            (TAlphaVar.here _ _ _))))) (TAlphaWff.neg (TAlphaWff.classEq (TAlphaClass.cv
          (TAlphaVar.there
            (freshVar_injective (((Class.cv (nb068AlphaDummy486))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb068AlphaDummy488 f))).fv) (by decide))
            (TAlphaVar.here _ _ _))) (TAlphaClass.cab (TAlphaWff.imp (TAlphaWff.neg
              (TAlphaWff.conj (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                  (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                          (TAlphaClass.cv (TAlphaVar.there
                              (show (nb068AlphaDummy493) ≠ (nb068AlphaDummy500) from (by
                                  unfold nb068AlphaDummy500;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0522) 1))))
                              (show (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy503 f) from
                                (by
                                  unfold nb068AlphaDummy503;
                                  with_reducible
                                    exact
                                      (Nat.ne_of_lt
                                        (mem_lt_freshVar (nb068_support_mem_0523 f) 1))))
                              (TAlphaVar.there
                                (show (nb068AlphaDummy493) ≠ (nb068AlphaDummy499) from (by
                                    unfold nb068AlphaDummy499;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0522) 0)))) (show
                                  (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy502 f) from (by
                                    unfold nb068AlphaDummy502;
                                    with_reducible
                                      exact
                                        (Nat.ne_of_lt
                                          (mem_lt_freshVar (nb068_support_mem_0523 f)
                                            0)))) (TAlphaVar.there
                                  (show (nb068AlphaDummy493) ≠ (nb068AlphaDummy497) from
                                    (by
                                      unfold nb068AlphaDummy497;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0520)
                                              0)))) (show
                                    (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy498 f) from
                                    (by
                                      unfold nb068AlphaDummy498;
                                      with_reducible
                                        exact
                                          (Nat.ne_of_lt
                                            (mem_lt_freshVar (nb068_support_mem_0521 f)
                                              0)))) (TAlphaVar.here _ _ _)))))) (TAlphaWff.ex
                          (TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _))
                              (TAlphaClass.reflOfClosed
                                [((nb068AlphaDummy501), (nb068AlphaDummy504 f)),
                                  ((nb068AlphaDummy500), (nb068AlphaDummy503 f)),
                                  ((nb068AlphaDummy499), (nb068AlphaDummy502 f)),
                                  ((nb068AlphaDummy497), (nb068AlphaDummy498 f)),
                                  ((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
                                  ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
                                  ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
                                  ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
                                  ((nb068AlphaDummy491), (nb068AlphaDummy492 f)),
                                  ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
                                  ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                                  ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                                  ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                                  ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                                  ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                                  ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                                  ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                                  ((nb068AlphaDummy001), x), ((nb068AlphaDummy003),
                                    (nb068AlphaDummy004 x y f))]
                                (synC1c) (by simp only [fv_syn_c1c])))
                            (TAlphaWff.neg (nb068SplitAlpha0123 x y f))))))))
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.there
                      (show (nb068AlphaDummy493) ≠ (nb068AlphaDummy497) from (by
                          unfold nb068AlphaDummy497;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0520) 0))))
                      (show (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy498 f) from (by
                          unfold nb068AlphaDummy498;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0521 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy497), (nb068AlphaDummy498 f)),
                      ((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
                      ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
                      ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
                      ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
                      ((nb068AlphaDummy491), (nb068AlphaDummy492 f)),
                      ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
                      ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                      ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                      ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                      ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                      ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                      ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))) (TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) (TAlphaClass.cv
                  (TAlphaVar.there (show (nb068AlphaDummy493) ≠ (nb068AlphaDummy497) from
                      (by
                        unfold nb068AlphaDummy497;
                        with_reducible
                          exact
                            (Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0520) 0))))
                    (show (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy498 f) from (by
                        unfold nb068AlphaDummy498;
                        with_reducible
                          exact
                            (Nat.ne_of_lt
                              (mem_lt_freshVar (nb068_support_mem_0521 f) 0))))
                    (TAlphaVar.here _ _ _)))) (TAlphaWff.neg (TAlphaWff.classMem (TAlphaClass.cv
                    (TAlphaVar.there
                      (show (nb068AlphaDummy493) ≠ (nb068AlphaDummy497) from (by
                          unfold nb068AlphaDummy497;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0520) 0))))
                      (show (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy498 f) from (by
                          unfold nb068AlphaDummy498;
                          with_reducible
                            exact
                              (Nat.ne_of_lt
                                (mem_lt_freshVar (nb068_support_mem_0521 f) 0))))
                      (TAlphaVar.here _ _ _))) (TAlphaClass.reflOfClosed
                    [((nb068AlphaDummy497), (nb068AlphaDummy498 f)),
                      ((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
                      ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
                      ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
                      ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
                      ((nb068AlphaDummy491), (nb068AlphaDummy492 f)),
                      ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
                      ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
                      ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
                      ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
                      ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
                      ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
                      ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
                      ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
                      ((nb068AlphaDummy001), x),
                      ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
                    (synCnnc) (by simp only [fv_syn_cnnc]))))))))))

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0125`. -/
@[expose]
noncomputable def nb068SplitAlpha0125 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy501), (nb068AlphaDummy504 f)),
        ((nb068AlphaDummy500), (nb068AlphaDummy503 f)),
        ((nb068AlphaDummy499), (nb068AlphaDummy502 f)),
        ((nb068AlphaDummy497), (nb068AlphaDummy498 f)),
        ((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
        ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
        ((nb068AlphaDummy519), (nb068AlphaDummy520 f)),
        ((nb068AlphaDummy517), (nb068AlphaDummy518 f)),
        ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
        ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
        ((nb068AlphaDummy515), (nb068AlphaDummy516 f)),
        ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classEq
          (synCin (Class.cv (nb068AlphaDummy500)) (Class.cv (nb068AlphaDummy501)))
          (synC0)) (Wff.neg (Wff.classEq (Class.cv (nb068AlphaDummy499))
            (synCun (Class.cv (nb068AlphaDummy500)) (Class.cv (nb068AlphaDummy501))))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (nb068AlphaDummy503 f))
            (Class.cv (nb068AlphaDummy504 f))) (synC0)) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy502 f))
            (synCun (Class.cv (nb068AlphaDummy503 f))
              (Class.cv (nb068AlphaDummy504 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_500_ne_507 (nb068_alphaDummy_503_ne_508 f) <|
              TAlphaVar.there nb068_alphaDummy_500_ne_505 (nb068_alphaDummy_503_ne_506 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_501_ne_507 (nb068_alphaDummy_504_ne_508 f) <|
          TAlphaVar.there nb068_alphaDummy_501_ne_505 (nb068_alphaDummy_504_ne_506 f) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
  TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_500_ne_511 (nb068_alphaDummy_503_ne_512 f) <|
      TAlphaVar.there nb068_alphaDummy_500_ne_509 (nb068_alphaDummy_503_ne_510 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy493))).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy495 f))).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there nb068_alphaDummy_501_ne_513 (nb068_alphaDummy_504_ne_514 f) <|
  TAlphaVar.there nb068_alphaDummy_501_ne_509 (nb068_alphaDummy_504_ne_510 f) (TAlphaVar.here _ _ _)

theorem nb068_alphaDummy_486_ne_493 : nb068AlphaDummy486 ≠ nb068AlphaDummy493 := by
  unfold nb068AlphaDummy493
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0518 0)

theorem nb068_alphaDummy_488_ne_495 (f : Var) :
    (nb068AlphaDummy488 f) ≠ (nb068AlphaDummy495 f) := by
  unfold nb068AlphaDummy495
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0519 f) 0)

theorem nb068_alphaDummy_486_ne_494 : nb068AlphaDummy486 ≠ nb068AlphaDummy494 := by
  unfold nb068AlphaDummy494
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0518 1)

theorem nb068_alphaDummy_488_ne_496 (f : Var) :
    (nb068AlphaDummy488 f) ≠ (nb068AlphaDummy496 f) := by
  unfold nb068AlphaDummy496
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0519 f) 1)

theorem nb068_alphaDummy_486_ne_519 : nb068AlphaDummy486 ≠ nb068AlphaDummy519 := by
  unfold nb068AlphaDummy519
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0548 0)

theorem nb068_alphaDummy_488_ne_520 (f : Var) :
    (nb068AlphaDummy488 f) ≠ (nb068AlphaDummy520 f) := by
  unfold nb068AlphaDummy520
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0549 f) 0)

theorem nb068_alphaDummy_486_ne_517 : nb068AlphaDummy486 ≠ nb068AlphaDummy517 := by
  unfold nb068AlphaDummy517
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0546 0)

theorem nb068_alphaDummy_488_ne_518 (f : Var) :
    (nb068AlphaDummy488 f) ≠ (nb068AlphaDummy518 f) := by
  unfold nb068AlphaDummy518
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0547 f) 0)

theorem nb068_alphaDummy_493_ne_500 : nb068AlphaDummy493 ≠ nb068AlphaDummy500 := by
  unfold nb068AlphaDummy500
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0522 1)

theorem nb068_alphaDummy_495_ne_503 (f : Var) :
    (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy503 f) := by
  unfold nb068AlphaDummy503
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0523 f) 1)

theorem nb068_alphaDummy_493_ne_499 : nb068AlphaDummy493 ≠ nb068AlphaDummy499 := by
  unfold nb068AlphaDummy499
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0522 0)

theorem nb068_alphaDummy_495_ne_502 (f : Var) :
    (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy502 f) := by
  unfold nb068AlphaDummy502
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0523 f) 0)

theorem nb068_alphaDummy_493_ne_497 : nb068AlphaDummy493 ≠ nb068AlphaDummy497 := by
  unfold nb068AlphaDummy497
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0520 0)

theorem nb068_alphaDummy_495_ne_498 (f : Var) :
    (nb068AlphaDummy495 f) ≠ (nb068AlphaDummy498 f) := by
  unfold nb068AlphaDummy498
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0521 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0126`. -/
@[expose]
noncomputable def nb068SplitAlpha0126 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy493), (nb068AlphaDummy495 f)),
        ((nb068AlphaDummy494), (nb068AlphaDummy496 f)),
        ((nb068AlphaDummy519), (nb068AlphaDummy520 f)),
        ((nb068AlphaDummy517), (nb068AlphaDummy518 f)),
        ((nb068AlphaDummy486), (nb068AlphaDummy488 f)),
        ((nb068AlphaDummy485), (nb068AlphaDummy487 f)),
        ((nb068AlphaDummy515), (nb068AlphaDummy516 f)),
        ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy493))
          (Class.cv (nb068AlphaDummy486))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy494))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy493)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy493)) (synC1c))
              (Class.cv (nb068AlphaDummy493))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy495 f))
          (Class.cv (nb068AlphaDummy488 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb068AlphaDummy496 f))
            (synCif (Wff.classMem (Class.cv (nb068AlphaDummy495 f)) (synCnnc))
              (synCplc (Class.cv (nb068AlphaDummy495 f)) (synC1c))
              (Class.cv (nb068AlphaDummy495 f)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_486_ne_493 (nb068_alphaDummy_488_ne_495 f) <|
      TAlphaVar.there nb068_alphaDummy_486_ne_494 (nb068_alphaDummy_488_ne_496 f) <|
      TAlphaVar.there nb068_alphaDummy_486_ne_519 (nb068_alphaDummy_488_ne_520 f) <|
      TAlphaVar.there nb068_alphaDummy_486_ne_517 (nb068_alphaDummy_488_ne_518 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy486))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy488 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb068_alphaDummy_493_ne_500 (nb068_alphaDummy_495_ne_503 f) <|
              TAlphaVar.there nb068_alphaDummy_493_ne_499 (nb068_alphaDummy_495_ne_502 f) <|
              TAlphaVar.there nb068_alphaDummy_493_ne_497 (nb068_alphaDummy_495_ne_498 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
          TAlphaWff.neg (nb068SplitAlpha0125 x y f)) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb068_alphaDummy_493_ne_497 (nb068_alphaDummy_495_ne_498 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_493_ne_497 (nb068_alphaDummy_495_ne_498 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_493_ne_497 (nb068_alphaDummy_495_ne_498 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb068_alphaDummy_328_ne_486 : nb068AlphaDummy328 ≠ nb068AlphaDummy486 := by
  unfold nb068AlphaDummy486
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0540 1)

theorem nb068_alphaDummy_331_ne_488 (f : Var) :
    (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy488 f) := by
  unfold nb068AlphaDummy488
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0542 f) 1)

theorem nb068_alphaDummy_328_ne_485 : nb068AlphaDummy328 ≠ nb068AlphaDummy485 := by
  unfold nb068AlphaDummy485
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0540 0)

theorem nb068_alphaDummy_331_ne_487 (f : Var) :
    (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy487 f) := by
  unfold nb068AlphaDummy487
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0542 f) 0)

theorem nb068_alphaDummy_328_ne_515 : nb068AlphaDummy328 ≠ nb068AlphaDummy515 := by
  unfold nb068AlphaDummy515
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0544 0)

theorem nb068_alphaDummy_331_ne_516 (f : Var) :
    (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy516 f) := by
  unfold nb068AlphaDummy516
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0545 f) 0)

theorem nb068_alphaDummy_328_ne_489 : nb068AlphaDummy328 ≠ nb068AlphaDummy489 := by
  unfold nb068AlphaDummy489
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb068_support_mem_0541 0)

theorem nb068_alphaDummy_331_ne_490 (f : Var) :
    (nb068AlphaDummy331 f) ≠ (nb068AlphaDummy490 f) := by
  unfold nb068AlphaDummy490
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb068_support_mem_0543 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb068_split_alpha_0127`. -/
@[expose]
noncomputable def nb068SplitAlpha0127 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb068AlphaDummy515), (nb068AlphaDummy516 f)),
        ((nb068AlphaDummy489), (nb068AlphaDummy490 f)),
        ((nb068AlphaDummy329), (nb068AlphaDummy332 f)),
        ((nb068AlphaDummy328), (nb068AlphaDummy331 f)),
        ((nb068AlphaDummy327), (nb068AlphaDummy330 f)),
        ((nb068AlphaDummy333), (nb068AlphaDummy334 f)),
        ((nb068AlphaDummy325), (nb068AlphaDummy326 f)),
        ((nb068AlphaDummy323), (nb068AlphaDummy324 f)),
        ((nb068AlphaDummy000), f), ((nb068AlphaDummy002), y),
        ((nb068AlphaDummy001), x),
        ((nb068AlphaDummy003), (nb068AlphaDummy004 x y f))]
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy515))
          (Class.cab (nb068AlphaDummy485)
            (synWrex (nb068AlphaDummy486) (Class.cv (nb068AlphaDummy328))
              (Wff.classEq (Class.cv (nb068AlphaDummy485))
                (synCun (synCphi (Class.cv (nb068AlphaDummy486))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb068AlphaDummy515))
            (Class.cab (nb068AlphaDummy485)
              (synWrex (nb068AlphaDummy486) (Class.cv (nb068AlphaDummy328))
                (Wff.classEq (Class.cv (nb068AlphaDummy485))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy486)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb068AlphaDummy516 f))
          (Class.cab (nb068AlphaDummy487 f)
            (synWrex (nb068AlphaDummy488 f) (Class.cv (nb068AlphaDummy331 f))
              (Wff.classEq (Class.cv (nb068AlphaDummy487 f))
                (synCun (synCphi (Class.cv (nb068AlphaDummy488 f)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb068AlphaDummy516 f))
            (Class.cab (nb068AlphaDummy487 f)
              (synWrex (nb068AlphaDummy488 f) (Class.cv (nb068AlphaDummy331 f))
                (Wff.classEq (Class.cv (nb068AlphaDummy487 f))
                  (synCun (synCphi (Class.cv (nb068AlphaDummy488 f)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb068_alphaDummy_328_ne_486 (nb068_alphaDummy_331_ne_488 f) <|
      TAlphaVar.there nb068_alphaDummy_328_ne_485 (nb068_alphaDummy_331_ne_487 f) <|
      TAlphaVar.there nb068_alphaDummy_328_ne_515 (nb068_alphaDummy_331_ne_516 f) <|
      TAlphaVar.there nb068_alphaDummy_328_ne_489 (nb068_alphaDummy_331_ne_490 f) <| TAlphaVar.there
        (freshVar_injective (((synCcnv (Class.cv (nb068AlphaDummy000)))).fv ∪ ((synCcnv (synCcnv
            (Class.cv (nb068AlphaDummy000))))).fv) (by decide))
        (freshVar_injective (((synCcnv (Class.cv f))).fv ∪ ((synCcnv (synCcnv (Class.cv f)))).fv)
            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb068AlphaDummy329))).fv ∪ ((Class.cv
            (nb068AlphaDummy328))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb068AlphaDummy332 f))).fv ∪ ((Class.cv (nb068AlphaDummy331
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.neg (nb068SplitAlpha0126 x y f))) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
