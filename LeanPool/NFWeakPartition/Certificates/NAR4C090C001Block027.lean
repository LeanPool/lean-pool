/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block026

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part078`. -/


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

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0056`. -/
@[expose]
noncomputable def nb090SplitAlpha0056 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy205 A), (nb090AlphaDummy206 h)),
        ((nb090AlphaDummy203 A), (nb090AlphaDummy204 h)),
        ((nb090AlphaDummy172 A), (nb090AlphaDummy174 h)),
        ((nb090AlphaDummy171 A), (nb090AlphaDummy173 h)),
        ((nb090AlphaDummy201 A), (nb090AlphaDummy202 h)),
        ((nb090AlphaDummy175 A), (nb090AlphaDummy176 h)),
        ((nb090AlphaDummy130 A), (nb090AlphaDummy132 h)),
        ((nb090AlphaDummy129 A), (nb090AlphaDummy131 h)),
        ((nb090AlphaDummy133 A), (nb090AlphaDummy134 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy205 A))
          (synCphi (Class.cv (nb090AlphaDummy172 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy205 A))
            (synCphi (Class.cv (nb090AlphaDummy172 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy206 h))
          (synCphi (Class.cv (nb090AlphaDummy174 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy206 h))
            (synCphi (Class.cv (nb090AlphaDummy174 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_179 A) (nb090_alphaDummy_174_ne_181 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_180 A) (nb090_alphaDummy_174_ne_182 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_205 A) (nb090_alphaDummy_174_ne_206 h) <|
      TAlphaVar.there (nb090_alphaDummy_172_ne_203 A) (nb090_alphaDummy_174_ne_204 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy172 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy174 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_186 A) (nb090_alphaDummy_181_ne_189 h) <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_185 A) (nb090_alphaDummy_181_ne_188 h) <|
              TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_186_ne_193 A)
                        (nb090_alphaDummy_189_ne_194 h) <| TAlphaVar.there
                        (nb090_alphaDummy_186_ne_191 A) (nb090_alphaDummy_189_ne_192 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_187_ne_193 A) (nb090_alphaDummy_190_ne_194 h) <|
                  TAlphaVar.there (nb090_alphaDummy_187_ne_191 A) (nb090_alphaDummy_190_ne_192 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_186_ne_197 A) (nb090_alphaDummy_189_ne_198 h) <|
              TAlphaVar.there (nb090_alphaDummy_186_ne_195 A) (nb090_alphaDummy_189_ne_196 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy179 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy181 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_187_ne_199 A) (nb090_alphaDummy_190_ne_200 h) <|
          TAlphaVar.there (nb090_alphaDummy_187_ne_195 A) (nb090_alphaDummy_190_ne_196 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_179_ne_183 A) (nb090_alphaDummy_181_ne_184 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part079`. -/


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

theorem nb090_alphaDummy_424_ne_429 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy429 A) := by
  unfold nb090AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0434 A) 0)

theorem nb090_alphaDummy_427_ne_430 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy430 h) := by
  unfold nb090AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0435 h) 0)

theorem nb090_alphaDummy_423_ne_429 (A : Class) :
    (nb090AlphaDummy423 A) ≠ (nb090AlphaDummy429 A) := by
  unfold nb090AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0432 A) 0)

theorem nb090_alphaDummy_426_ne_430 (h : Var) :
    (nb090AlphaDummy426 h) ≠ (nb090AlphaDummy430 h) := by
  unfold nb090AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0433 h) 0)

theorem nb090_alphaDummy_424_ne_432 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy432 A) := by
  unfold nb090AlphaDummy432
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0464 A) 1)

theorem nb090_alphaDummy_427_ne_434 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy434 h) := by
  unfold nb090AlphaDummy434
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0466 h) 1)

theorem nb090_alphaDummy_424_ne_431 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy431 A) := by
  unfold nb090AlphaDummy431
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0464 A) 0)

theorem nb090_alphaDummy_427_ne_433 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy433 h) := by
  unfold nb090AlphaDummy433
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0466 h) 0)

theorem nb090_alphaDummy_424_ne_461 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy461 A) := by
  unfold nb090AlphaDummy461
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0468 A) 0)

theorem nb090_alphaDummy_427_ne_462 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy462 h) := by
  unfold nb090AlphaDummy462
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0469 h) 0)

theorem nb090_alphaDummy_424_ne_435 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy435 A) := by
  unfold nb090AlphaDummy435
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0465 A) 0)

theorem nb090_alphaDummy_427_ne_436 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy436 h) := by
  unfold nb090AlphaDummy436
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0467 h) 0)

theorem nb090_alphaDummy_425_ne_468 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy468 A) := by
  unfold nb090AlphaDummy468
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0502 A) 1)

theorem nb090_alphaDummy_428_ne_470 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy470 h) := by
  unfold nb090AlphaDummy470
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0504 h) 1)

theorem nb090_alphaDummy_425_ne_467 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy467 A) := by
  unfold nb090AlphaDummy467
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0502 A) 0)

theorem nb090_alphaDummy_428_ne_469 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy469 h) := by
  unfold nb090AlphaDummy469
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0504 h) 0)

theorem nb090_alphaDummy_425_ne_497 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy497 A) := by
  unfold nb090AlphaDummy497
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0506 A) 0)

theorem nb090_alphaDummy_428_ne_498 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy498 h) := by
  unfold nb090AlphaDummy498
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0507 h) 0)

theorem nb090_alphaDummy_425_ne_471 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy471 A) := by
  unfold nb090AlphaDummy471
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0503 A) 0)

theorem nb090_alphaDummy_428_ne_472 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy472 h) := by
  unfold nb090AlphaDummy472
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0505 h) 0)

theorem nb090_alphaDummy_424_ne_582 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy582 A) := by
  unfold nb090AlphaDummy582
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0632 A) 1)

theorem nb090_alphaDummy_427_ne_584 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy584 h) := by
  unfold nb090AlphaDummy584
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0634 h) 1)

theorem nb090_alphaDummy_424_ne_581 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy581 A) := by
  unfold nb090AlphaDummy581
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0632 A) 0)

theorem nb090_alphaDummy_427_ne_583 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy583 h) := by
  unfold nb090AlphaDummy583
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0634 h) 0)

theorem nb090_alphaDummy_424_ne_611 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy611 A) := by
  unfold nb090AlphaDummy611
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0636 A) 0)

theorem nb090_alphaDummy_427_ne_612 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy612 h) := by
  unfold nb090AlphaDummy612
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0637 h) 0)

theorem nb090_alphaDummy_424_ne_585 (A : Class) :
    (nb090AlphaDummy424 A) ≠ (nb090AlphaDummy585 A) := by
  unfold nb090AlphaDummy585
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0633 A) 0)

theorem nb090_alphaDummy_427_ne_586 (h : Var) :
    (nb090AlphaDummy427 h) ≠ (nb090AlphaDummy586 h) := by
  unfold nb090AlphaDummy586
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0635 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0057`. -/
@[expose]
noncomputable def nb090SplitAlpha0057 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classEq (Class.cv (nb090AlphaDummy429 A))
          (synCop (Class.cv (nb090AlphaDummy423 A)) (Class.cv (nb090AlphaDummy424 A))))
        (Wff.neg (synWex (nb090AlphaDummy425 A) (synWa
              (synWbr (Class.cv (nb090AlphaDummy423 A))
                (synCcnv (synCcnv (Class.cv (nb090AlphaDummy000 A))))
                (Class.cv (nb090AlphaDummy425 A)))
              (synWbr (Class.cv (nb090AlphaDummy425 A))
                (synCcnv (Class.cv (nb090AlphaDummy000 A)))
                (Class.cv (nb090AlphaDummy424 A)))))))
      (Wff.imp (Wff.classEq (Class.cv (nb090AlphaDummy430 h))
          (synCop (Class.cv (nb090AlphaDummy426 h)) (Class.cv (nb090AlphaDummy427 h))))
        (Wff.neg (synWex (nb090AlphaDummy428 h) (synWa
              (synWbr (Class.cv (nb090AlphaDummy426 h))
                (synCcnv (synCcnv (Class.cv h))) (Class.cv (nb090AlphaDummy428 h)))
              (synWbr (Class.cv (nb090AlphaDummy428 h)) (synCcnv (Class.cv h))
                (Class.cv (nb090AlphaDummy427 h))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_424_ne_429 A))
            (Ne.symm (nb090_alphaDummy_427_ne_430 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_423_ne_429 A)) (Ne.symm (nb090_alphaDummy_426_ne_430 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0038 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_432 A) (nb090_alphaDummy_427_ne_434 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_431 A) (nb090_alphaDummy_427_ne_433 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_461 A) (nb090_alphaDummy_427_ne_462 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_435 A) (nb090_alphaDummy_427_ne_436 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy423 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy424 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy426 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy427 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb090SplitAlpha0039 v u A h) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.neg <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0040 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_425_ne_468 A) (nb090_alphaDummy_428_ne_470 h) <|
              TAlphaVar.there (nb090_alphaDummy_425_ne_467 A) (nb090_alphaDummy_428_ne_469 h) <|
              TAlphaVar.there (nb090_alphaDummy_425_ne_497 A) (nb090_alphaDummy_428_ne_498 h) <|
              TAlphaVar.there (nb090_alphaDummy_425_ne_471 A) (nb090_alphaDummy_428_ne_472 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy423 A))).fv ∪ ((Class.cv
                    (nb090AlphaDummy425 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy426 h))).fv ∪ ((Class.cv
                    (nb090AlphaDummy428 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0041 v u A h))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
            (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
      TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (nb090SplitAlpha0050 v u A h)))) <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0051 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_582 A) (nb090_alphaDummy_427_ne_584 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_581 A) (nb090_alphaDummy_427_ne_583 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_611 A) (nb090_alphaDummy_427_ne_612 h) <|
          TAlphaVar.there (nb090_alphaDummy_424_ne_585 A) (nb090_alphaDummy_427_ne_586 h) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv ∪ ((synCcnv
                (synCcnv (Class.cv (nb090AlphaDummy000 A))))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv h))).fv ∪ ((synCcnv (synCcnv (Class.cv
                h)))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy425 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy424 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy428 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy427 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0052 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_130_ne_133 A))
            (Ne.symm (nb090_alphaDummy_132_ne_134 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_129_ne_133 A)) (Ne.symm (nb090_alphaDummy_131_ne_134 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0053 v u A h))) <|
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
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy129 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy130 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy131 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy132 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0054 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0055 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_172 A) (nb090_alphaDummy_131_ne_174 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_171 A) (nb090_alphaDummy_131_ne_173 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_201 A) (nb090_alphaDummy_131_ne_202 h) <|
          TAlphaVar.there (nb090_alphaDummy_129_ne_175 A) (nb090_alphaDummy_131_ne_176 h) <|
          TAlphaVar.there (freshVar_injective (((Class.cv (nb090AlphaDummy000 A))).fv) (by decide))
            (freshVar_injective (((Class.cv h)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy130 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy129 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy132 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy131 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0056 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_425 A) (nb090_alphaDummy_h_ne_428 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_424 A) (nb090_alphaDummy_h_ne_427 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_423 A) (nb090_alphaDummy_h_ne_426 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_429 A) (nb090_alphaDummy_h_ne_430 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_421 A) (nb090_alphaDummy_h_ne_422 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_419 A) (nb090_alphaDummy_h_ne_420 h) <|
  TAlphaVar.here _ _ _

theorem nb090_wpp_notmem_1584 (A : Class) : (nb090AlphaDummy421 A) ∉ ((synCid)).fv :=
  by simpa only [nb090AlphaDummy421, fv_syn_cid] using (nb090_compact_fv_empty_0340 A)

theorem nb090_wpp_notmem_1585 (h : Var) : (nb090AlphaDummy422 h) ∉ ((synCid)).fv := by
  simpa only [nb090AlphaDummy422, fv_syn_cid] using (nb090_compact_fv_empty_0341 h)

theorem nb090_wpp_notmem_1586 (A : Class) : (nb090AlphaDummy419 A) ∉ ((synCid)).fv :=
  by simpa only [nb090AlphaDummy419, fv_syn_cid] using (nb090_compact_fv_empty_0342 A)

theorem nb090_wpp_notmem_1587 (h : Var) : (nb090AlphaDummy420 h) ∉ ((synCid)).fv := by
  simpa only [nb090AlphaDummy420, fv_syn_cid] using (nb090_compact_fv_empty_0343 h)

theorem nb090_compact_envfresh_0196 (v : Var) (u : Var) (A : Class) (h : Var) :
    TEnvFresh
      [((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synCid)).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb090AlphaDummy421 A) (nb090AlphaDummy422 h)
      (nb090_wpp_notmem_1584 A) (nb090_wpp_notmem_1585 h)
      (TEnvFresh.consFresh (nb090AlphaDummy419 A) (nb090AlphaDummy420 h)
        (nb090_wpp_notmem_1586 A) (nb090_wpp_notmem_1587 h)
        (TEnvFresh.consFresh (nb090AlphaDummy000 A) h (nb090_wpp_notmem_0606 A)
          (nb090_wpp_notmem_0607 h)
          (TEnvFresh.consFresh (nb090AlphaDummy002 A) v (nb090_wpp_notmem_0608 A)
            (nb090_wpp_notmem_0609 v)
            (TEnvFresh.consFresh (nb090AlphaDummy001 A) u (nb090_wpp_notmem_0610 A)
              (nb090_wpp_notmem_0611 u) (TEnvFresh.consFresh (nb090AlphaDummy003 A)
                (nb090AlphaDummy004 v u A h) (nb090_wpp_notmem_0612 A)
                (nb090_wpp_notmem_0613 v u A h) (TEnvFresh.nil ((synCid)).fv)))))))

/-- Checked nominal proof certificate identified upstream as `nb090_wpp_refl_0196`. -/
@[expose]
noncomputable def nb090WppRefl0196 (v : Var) (u : Var) (A : Class) (h : Var) :
    TReflOn
      [((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      ((synCid)).fv :=
  TEnvFresh.reflOn (nb090_compact_envfresh_0196 v u A h)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
