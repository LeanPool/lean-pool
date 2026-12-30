/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part027

/-! NF weak partition development: NAR4H5C095M3Part028. -/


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0055`. -/
@[expose]
noncomputable def nb095SplitAlpha0055 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy167 D R S_cls E), (nb095AlphaDummy168 f)),
        ((nb095AlphaDummy165 D R S_cls E), (nb095AlphaDummy166 f)),
        ((nb095AlphaDummy134 D R S_cls E), (nb095AlphaDummy136 f)),
        ((nb095AlphaDummy133 D R S_cls E), (nb095AlphaDummy135 f)),
        ((nb095AlphaDummy163 D R S_cls E), (nb095AlphaDummy164 f)),
        ((nb095AlphaDummy137 D R S_cls E), (nb095AlphaDummy138 f)),
        ((nb095AlphaDummy092 D R S_cls E), (nb095AlphaDummy094 f)),
        ((nb095AlphaDummy091 D R S_cls E), (nb095AlphaDummy093 f)),
        ((nb095AlphaDummy095 D R S_cls E), (nb095AlphaDummy096 f)),
        ((nb095AlphaDummy387 D R S_cls E), (nb095AlphaDummy390 f)),
        ((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy167 D R S_cls E))
          (synCphi (Class.cv (nb095AlphaDummy134 D R S_cls E)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy167 D R S_cls E))
            (synCphi (Class.cv (nb095AlphaDummy134 D R S_cls E))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy168 f))
          (synCphi (Class.cv (nb095AlphaDummy136 f)))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy168 f))
            (synCphi (Class.cv (nb095AlphaDummy136 f)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_141 D R S_cls E) (nb095_alphaDummy_136_ne_143 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_142 D R S_cls E) (nb095_alphaDummy_136_ne_144 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_167 D R S_cls E) (nb095_alphaDummy_136_ne_168 f) <|
      TAlphaVar.there (nb095_alphaDummy_134_ne_165 D R S_cls E) (nb095_alphaDummy_136_ne_166 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy134 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy136 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_141_ne_148 D R S_cls E)
                (nb095_alphaDummy_143_ne_151 f) <| TAlphaVar.there
                (nb095_alphaDummy_141_ne_147 D R S_cls E) (nb095_alphaDummy_143_ne_150 f) <|
              TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E)
                (nb095_alphaDummy_143_ne_146 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb095_alphaDummy_148_ne_155 D R S_cls E)
                        (nb095_alphaDummy_151_ne_156 f) <| TAlphaVar.there
                        (nb095_alphaDummy_148_ne_153 D R S_cls E) (nb095_alphaDummy_151_ne_154 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                            ((synC1c)).fv) (by decide))
                        (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_149_ne_155 D R S_cls E)
                    (nb095_alphaDummy_152_ne_156 f) <| TAlphaVar.there
                    (nb095_alphaDummy_149_ne_153 D R S_cls E) (nb095_alphaDummy_152_ne_154 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_148_ne_159 D R S_cls E)
                (nb095_alphaDummy_151_ne_160 f) <| TAlphaVar.there
                (nb095_alphaDummy_148_ne_157 D R S_cls E) (nb095_alphaDummy_151_ne_158 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy141 D R S_cls E))).fv ∪
                    ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy143 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_149_ne_161 D R S_cls E)
            (nb095_alphaDummy_152_ne_162 f) <| TAlphaVar.there
            (nb095_alphaDummy_149_ne_157 D R S_cls E) (nb095_alphaDummy_152_ne_158 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E)
            (nb095_alphaDummy_143_ne_146 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E) (nb095_alphaDummy_143_ne_146 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_141_ne_145 D R S_cls E) (nb095_alphaDummy_143_ne_146 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb095_alphaDummy_386_ne_391 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy391 D R S_cls E) := by
  unfold nb095AlphaDummy391
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0392 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_392 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy392 f) := by
  unfold nb095AlphaDummy392
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0393 f) 0)

theorem nb095_alphaDummy_385_ne_391 (D R S_cls E : Class) :
    (nb095AlphaDummy385 D R S_cls E) ≠ (nb095AlphaDummy391 D R S_cls E) := by
  unfold nb095AlphaDummy391
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0390 D R S_cls E) 0)

theorem nb095_alphaDummy_388_ne_392 (f : Var) :
    (nb095AlphaDummy388 f) ≠ (nb095AlphaDummy392 f) := by
  unfold nb095AlphaDummy392
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0391 f) 0)

theorem nb095_alphaDummy_386_ne_394 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy394 D R S_cls E) := by
  unfold nb095AlphaDummy394
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0422 D R S_cls E) 1)

theorem nb095_alphaDummy_389_ne_396 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy396 f) := by
  unfold nb095AlphaDummy396
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0424 f) 1)

theorem nb095_alphaDummy_386_ne_393 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy393 D R S_cls E) := by
  unfold nb095AlphaDummy393
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0422 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_395 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy395 f) := by
  unfold nb095AlphaDummy395
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0424 f) 0)

theorem nb095_alphaDummy_386_ne_423 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy423 D R S_cls E) := by
  unfold nb095AlphaDummy423
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0426 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_424 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy424 f) := by
  unfold nb095AlphaDummy424
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0427 f) 0)

theorem nb095_alphaDummy_386_ne_397 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy397 D R S_cls E) := by
  unfold nb095AlphaDummy397
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0423 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_398 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy398 f) := by
  unfold nb095AlphaDummy398
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0425 f) 0)

theorem nb095_alphaDummy_387_ne_430 (D R S_cls E : Class) :
    (nb095AlphaDummy387 D R S_cls E) ≠ (nb095AlphaDummy430 D R S_cls E) := by
  unfold nb095AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0460 D R S_cls E) 1)

theorem nb095_alphaDummy_390_ne_432 (f : Var) :
    (nb095AlphaDummy390 f) ≠ (nb095AlphaDummy432 f) := by
  unfold nb095AlphaDummy432
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0462 f) 1)

theorem nb095_alphaDummy_387_ne_429 (D R S_cls E : Class) :
    (nb095AlphaDummy387 D R S_cls E) ≠ (nb095AlphaDummy429 D R S_cls E) := by
  unfold nb095AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0460 D R S_cls E) 0)

theorem nb095_alphaDummy_390_ne_431 (f : Var) :
    (nb095AlphaDummy390 f) ≠ (nb095AlphaDummy431 f) := by
  unfold nb095AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0462 f) 0)

theorem nb095_alphaDummy_387_ne_459 (D R S_cls E : Class) :
    (nb095AlphaDummy387 D R S_cls E) ≠ (nb095AlphaDummy459 D R S_cls E) := by
  unfold nb095AlphaDummy459
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0464 D R S_cls E) 0)

theorem nb095_alphaDummy_390_ne_460 (f : Var) :
    (nb095AlphaDummy390 f) ≠ (nb095AlphaDummy460 f) := by
  unfold nb095AlphaDummy460
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0465 f) 0)

theorem nb095_alphaDummy_387_ne_433 (D R S_cls E : Class) :
    (nb095AlphaDummy387 D R S_cls E) ≠ (nb095AlphaDummy433 D R S_cls E) := by
  unfold nb095AlphaDummy433
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0461 D R S_cls E) 0)

theorem nb095_alphaDummy_390_ne_434 (f : Var) :
    (nb095AlphaDummy390 f) ≠ (nb095AlphaDummy434 f) := by
  unfold nb095AlphaDummy434
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0463 f) 0)

theorem nb095_alphaDummy_386_ne_544 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy544 D R S_cls E) := by
  unfold nb095AlphaDummy544
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0590 D R S_cls E) 1)

theorem nb095_alphaDummy_389_ne_546 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy546 f) := by
  unfold nb095AlphaDummy546
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0592 f) 1)

theorem nb095_alphaDummy_386_ne_543 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy543 D R S_cls E) := by
  unfold nb095AlphaDummy543
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0590 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_545 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy545 f) := by
  unfold nb095AlphaDummy545
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0592 f) 0)

theorem nb095_alphaDummy_386_ne_573 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy573 D R S_cls E) := by
  unfold nb095AlphaDummy573
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0594 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_574 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy574 f) := by
  unfold nb095AlphaDummy574
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0595 f) 0)

theorem nb095_alphaDummy_386_ne_547 (D R S_cls E : Class) :
    (nb095AlphaDummy386 D R S_cls E) ≠ (nb095AlphaDummy547 D R S_cls E) := by
  unfold nb095AlphaDummy547
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0591 D R S_cls E) 0)

theorem nb095_alphaDummy_389_ne_548 (f : Var) :
    (nb095AlphaDummy389 f) ≠ (nb095AlphaDummy548 f) := by
  unfold nb095AlphaDummy548
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0593 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0056`. -/
@[expose]
noncomputable def nb095SplitAlpha0056 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy386 D R S_cls E), (nb095AlphaDummy389 f)),
        ((nb095AlphaDummy385 D R S_cls E), (nb095AlphaDummy388 f)),
        ((nb095AlphaDummy391 D R S_cls E), (nb095AlphaDummy392 f)),
        ((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classEq (Class.cv (nb095AlphaDummy391 D R S_cls E))
          (synCop (Class.cv (nb095AlphaDummy385 D R S_cls E))
            (Class.cv (nb095AlphaDummy386 D R S_cls E)))) (Wff.neg
          (synWex (nb095AlphaDummy387 D R S_cls E) (synWa
              (synWbr (Class.cv (nb095AlphaDummy385 D R S_cls E))
                (synCcnv (synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E))))
                (Class.cv (nb095AlphaDummy387 D R S_cls E)))
              (synWbr (Class.cv (nb095AlphaDummy387 D R S_cls E))
                (synCcnv (Class.cv (nb095AlphaDummy000 D R S_cls E)))
                (Class.cv (nb095AlphaDummy386 D R S_cls E)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb095AlphaDummy392 f))
          (synCop (Class.cv (nb095AlphaDummy388 f)) (Class.cv (nb095AlphaDummy389 f))))
        (Wff.neg (synWex (nb095AlphaDummy390 f) (synWa
              (synWbr (Class.cv (nb095AlphaDummy388 f))
                (synCcnv (synCcnv (Class.cv f))) (Class.cv (nb095AlphaDummy390 f)))
              (synWbr (Class.cv (nb095AlphaDummy390 f)) (synCcnv (Class.cv f))
                (Class.cv (nb095AlphaDummy389 f))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_386_ne_391 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_389_ne_392 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_385_ne_391 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_388_ne_392 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0037 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_386_ne_394 D R S_cls E)
            (nb095_alphaDummy_389_ne_396 f) <| TAlphaVar.there
            (nb095_alphaDummy_386_ne_393 D R S_cls E) (nb095_alphaDummy_389_ne_395 f) <|
          TAlphaVar.there (nb095_alphaDummy_386_ne_423 D R S_cls E)
            (nb095_alphaDummy_389_ne_424 f) <| TAlphaVar.there
            (nb095_alphaDummy_386_ne_397 D R S_cls E) (nb095_alphaDummy_389_ne_398 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective _ (by decide)) (freshVar_injective _ (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.neg (nb095SplitAlpha0038 x u D R S_cls f E)) <| TAlphaWff.neg <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0039 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_387_ne_430 D R S_cls E)
                (nb095_alphaDummy_390_ne_432 f) <| TAlphaVar.there
                (nb095_alphaDummy_387_ne_429 D R S_cls E) (nb095_alphaDummy_390_ne_431 f) <|
              TAlphaVar.there (nb095_alphaDummy_387_ne_459 D R S_cls E)
                (nb095_alphaDummy_390_ne_460 f) <| TAlphaVar.there
                (nb095_alphaDummy_387_ne_433 D R S_cls E) (nb095_alphaDummy_390_ne_434 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective _ (by decide))
                (freshVar_injective _ (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj (nb095SplitAlpha0040 x u D R S_cls f E) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.ex <|
      TAlphaWff.neg (nb095SplitAlpha0049 x u D R S_cls f E dv_f_u dv_f_x)) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0050 x u D R S_cls f E))) <|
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
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.conj (nb095SplitAlpha0051 x u D R S_cls f E) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb095_alphaDummy_092_ne_095 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_094_ne_096 f)) <| TAlphaVar.there
            (Ne.symm (nb095_alphaDummy_091_ne_095 D R S_cls E))
            (Ne.symm (nb095_alphaDummy_093_ne_096 f)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0052 x u D R S_cls f E))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0053 x u D R S_cls f E))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0054 x u D R S_cls f E))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0055 x u D R S_cls f E))) <|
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
  TAlphaVar.there (nb095_alphaDummy_000_ne_383 D R S_cls E) (nb095_alphaDummy_f_ne_384 f) <|
  TAlphaVar.there (nb095_alphaDummy_000_ne_381 D R S_cls E) (nb095_alphaDummy_f_ne_382 f) <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_u <|
  TAlphaVar.there (freshVar_injective _ (by decide)) dv_f_x (TAlphaVar.here _ _ _)

theorem nb095_wpp_notmem_1488 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy383 D R S_cls E) ∉ ((synCid)).fv := by
  simpa only [nb095AlphaDummy383, fv_syn_cid] using
    (nb095_compact_fv_empty_0312 D R S_cls E)

theorem nb095_wpp_notmem_1489 (f : Var) : (nb095AlphaDummy384 f) ∉ ((synCid)).fv := by
  simpa only [nb095AlphaDummy384, fv_syn_cid] using (nb095_compact_fv_empty_0313 f)

theorem nb095_wpp_notmem_1490 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy381 D R S_cls E) ∉ ((synCid)).fv := by
  simpa only [nb095AlphaDummy381, fv_syn_cid] using
    (nb095_compact_fv_empty_0314 D R S_cls E)

theorem nb095_wpp_notmem_1491 (f : Var) : (nb095AlphaDummy382 f) ∉ ((synCid)).fv := by
  simpa only [nb095AlphaDummy382, fv_syn_cid] using (nb095_compact_fv_empty_0315 f)

theorem nb095_compact_envfresh_0192 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TEnvFresh
      [((nb095AlphaDummy383 D R S_cls E), (nb095AlphaDummy384 f)),
        ((nb095AlphaDummy381 D R S_cls E), (nb095AlphaDummy382 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      ((synCid)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb095AlphaDummy383 D R S_cls E) (nb095AlphaDummy384 f)
      (nb095_wpp_notmem_1488 D R S_cls E) (nb095_wpp_notmem_1489 f)
      (TEnvFresh.consFresh (nb095AlphaDummy381 D R S_cls E) (nb095AlphaDummy382 f)
        (nb095_wpp_notmem_1490 D R S_cls E) (nb095_wpp_notmem_1491 f)
        (TEnvFresh.consFresh (nb095AlphaDummy001 D R S_cls E) u
          (nb095_wpp_notmem_0510 D R S_cls E) (nb095_wpp_notmem_0511 u)
          (TEnvFresh.consFresh (nb095AlphaDummy002 D R S_cls E) x
            (nb095_wpp_notmem_0512 D R S_cls E) (nb095_wpp_notmem_0513 x)
            (TEnvFresh.consFresh (nb095AlphaDummy000 D R S_cls E) f
              (nb095_wpp_notmem_0514 D R S_cls E) (nb095_wpp_notmem_0515 f)
              (TEnvFresh.nil ((synCid)).fv))))))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
