/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C095M3Part020

/-! NF weak partition development: NAR4H5C095M3Part021. -/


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

theorem nb095_alphaDummy_295_ne_300 (D R S_cls E : Class) :
    (nb095AlphaDummy295 D R S_cls E) ≠ (nb095AlphaDummy300 D R S_cls E) := by
  unfold nb095AlphaDummy300
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0324 D R S_cls E) 1)

theorem nb095_alphaDummy_297_ne_302 (f : Var) :
    (nb095AlphaDummy297 f) ≠ (nb095AlphaDummy302 f) := by
  unfold nb095AlphaDummy302
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0326 f) 1)

theorem nb095_alphaDummy_295_ne_299 (D R S_cls E : Class) :
    (nb095AlphaDummy295 D R S_cls E) ≠ (nb095AlphaDummy299 D R S_cls E) := by
  unfold nb095AlphaDummy299
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0324 D R S_cls E) 0)

theorem nb095_alphaDummy_297_ne_301 (f : Var) :
    (nb095AlphaDummy297 f) ≠ (nb095AlphaDummy301 f) := by
  unfold nb095AlphaDummy301
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0326 f) 0)

theorem nb095_alphaDummy_295_ne_329 (D R S_cls E : Class) :
    (nb095AlphaDummy295 D R S_cls E) ≠ (nb095AlphaDummy329 D R S_cls E) := by
  unfold nb095AlphaDummy329
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0328 D R S_cls E) 0)

theorem nb095_alphaDummy_297_ne_330 (f : Var) :
    (nb095AlphaDummy297 f) ≠ (nb095AlphaDummy330 f) := by
  unfold nb095AlphaDummy330
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0329 f) 0)

theorem nb095_alphaDummy_295_ne_303 (D R S_cls E : Class) :
    (nb095AlphaDummy295 D R S_cls E) ≠ (nb095AlphaDummy303 D R S_cls E) := by
  unfold nb095AlphaDummy303
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0325 D R S_cls E) 0)

theorem nb095_alphaDummy_297_ne_304 (f : Var) :
    (nb095AlphaDummy297 f) ≠ (nb095AlphaDummy304 f) := by
  unfold nb095AlphaDummy304
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0327 f) 0)

theorem nb095_alphaDummy_000_ne_296 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy296 D R S_cls E) := by
  unfold nb095AlphaDummy296
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0338 D R S_cls E) 1)

theorem nb095_alphaDummy_f_ne_298 (f : Var) : f ≠ (nb095AlphaDummy298 f) := by
  unfold nb095AlphaDummy298
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0339 f) 1)

theorem nb095_alphaDummy_000_ne_295 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy295 D R S_cls E) := by
  unfold nb095AlphaDummy295
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0338 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_297 (f : Var) : f ≠ (nb095AlphaDummy297 f) := by
  unfold nb095AlphaDummy297
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0339 f) 0)

theorem nb095_alphaDummy_000_ne_293 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy293 D R S_cls E) := by
  unfold nb095AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0336 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_294 (u : Var) (S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy294 u S_cls f E) := by
  unfold nb095AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0337 u S_cls f E) 0)

theorem nb095_alphaDummy_000_ne_291 (D R S_cls E : Class) :
    (nb095AlphaDummy000 D R S_cls E) ≠ (nb095AlphaDummy291 D R S_cls E) := by
  unfold nb095AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0334 D R S_cls E) 0)

theorem nb095_alphaDummy_f_ne_292 (u : Var) (S_cls : Class) (f : Var) (E : Class) :
    f ≠ (nb095AlphaDummy292 u S_cls f E) := by
  unfold nb095AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0335 u S_cls f E) 0)

theorem nb095_alphaDummy_001_ne_343 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy343 D R S_cls E) := by
  unfold nb095AlphaDummy343
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0350 D R S_cls E) 0)

theorem nb095_alphaDummy_u_ne_344 (u : Var) : u ≠ (nb095AlphaDummy344 u) := by
  unfold nb095AlphaDummy344
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0351 u) 0)

theorem nb095_alphaDummy_001_ne_340 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy340 D R S_cls E) := by
  unfold nb095AlphaDummy340
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0348 D R S_cls E) 1)

theorem nb095_alphaDummy_u_ne_342 (u : Var) (S_cls : Class) : u ≠ (nb095AlphaDummy342 u S_cls) := by
  unfold nb095AlphaDummy342
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0349 u S_cls) 1)

theorem nb095_alphaDummy_001_ne_339 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy339 D R S_cls E) := by
  unfold nb095AlphaDummy339
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0348 D R S_cls E) 0)

theorem nb095_alphaDummy_u_ne_341 (u : Var) (S_cls : Class) : u ≠ (nb095AlphaDummy341 u S_cls) := by
  unfold nb095AlphaDummy341
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0349 u S_cls) 0)

theorem nb095_alphaDummy_001_ne_337 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy337 D R S_cls E) := by
  unfold nb095AlphaDummy337
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0346 D R S_cls E) 0)

theorem nb095_alphaDummy_u_ne_338 (u : Var) (S_cls E : Class) :
    u ≠ (nb095AlphaDummy338 u S_cls E) := by
  unfold nb095AlphaDummy338
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0347 u S_cls E) 0)

theorem nb095_alphaDummy_001_ne_335 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy335 D R S_cls E) := by
  unfold nb095AlphaDummy335
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0344 D R S_cls E) 0)

theorem nb095_alphaDummy_u_ne_336 (u : Var) (S_cls E : Class) :
    u ≠ (nb095AlphaDummy336 u S_cls E) := by
  unfold nb095AlphaDummy336
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0345 u S_cls E) 0)

theorem nb095_alphaDummy_001_ne_293 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy293 D R S_cls E) := by
  unfold nb095AlphaDummy293
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0342 D R S_cls E) 0)

theorem nb095_alphaDummy_u_ne_294 (u : Var) (S_cls : Class) (f : Var) (E : Class) :
    u ≠ (nb095AlphaDummy294 u S_cls f E) := by
  unfold nb095AlphaDummy294
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0343 u S_cls f E) 0)

theorem nb095_alphaDummy_001_ne_291 (D R S_cls E : Class) :
    (nb095AlphaDummy001 D R S_cls E) ≠ (nb095AlphaDummy291 D R S_cls E) := by
  unfold nb095AlphaDummy291
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0340 D R S_cls E) 0)

theorem nb095_alphaDummy_u_ne_292 (u : Var) (S_cls : Class) (f : Var) (E : Class) :
    u ≠ (nb095AlphaDummy292 u S_cls f E) := by
  unfold nb095AlphaDummy292
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0341 u S_cls f E) 0)

theorem nb095_alphaDummy_339_ne_346 (D R S_cls E : Class) :
    (nb095AlphaDummy339 D R S_cls E) ≠ (nb095AlphaDummy346 D R S_cls E) := by
  unfold nb095AlphaDummy346
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0380 D R S_cls E) 1)

theorem nb095_alphaDummy_341_ne_348 (u : Var) (S_cls : Class) :
    (nb095AlphaDummy341 u S_cls) ≠ (nb095AlphaDummy348 u S_cls) := by
  unfold nb095AlphaDummy348
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0382 u S_cls) 1)

theorem nb095_alphaDummy_339_ne_345 (D R S_cls E : Class) :
    (nb095AlphaDummy339 D R S_cls E) ≠ (nb095AlphaDummy345 D R S_cls E) := by
  unfold nb095AlphaDummy345
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0380 D R S_cls E) 0)

theorem nb095_alphaDummy_341_ne_347 (u : Var) (S_cls : Class) :
    (nb095AlphaDummy341 u S_cls) ≠ (nb095AlphaDummy347 u S_cls) := by
  unfold nb095AlphaDummy347
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0382 u S_cls) 0)

theorem nb095_alphaDummy_339_ne_375 (D R S_cls E : Class) :
    (nb095AlphaDummy339 D R S_cls E) ≠ (nb095AlphaDummy375 D R S_cls E) := by
  unfold nb095AlphaDummy375
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0384 D R S_cls E) 0)

theorem nb095_alphaDummy_341_ne_376 (u : Var) (S_cls : Class) :
    (nb095AlphaDummy341 u S_cls) ≠ (nb095AlphaDummy376 u S_cls) := by
  unfold nb095AlphaDummy376
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0385 u S_cls) 0)

theorem nb095_alphaDummy_339_ne_349 (D R S_cls E : Class) :
    (nb095AlphaDummy339 D R S_cls E) ≠ (nb095AlphaDummy349 D R S_cls E) := by
  unfold nb095AlphaDummy349
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0381 D R S_cls E) 0)

theorem nb095_alphaDummy_341_ne_350 (u : Var) (S_cls : Class) :
    (nb095AlphaDummy341 u S_cls) ≠ (nb095AlphaDummy350 u S_cls) := by
  unfold nb095AlphaDummy350
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb095_support_mem_0383 u S_cls) 0)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0034`. -/
@[expose]
noncomputable def nb095SplitAlpha0034 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) (dv_E_f : f ∉ E.fv) (dv_E_u : u ∉ E.fv)
    (dv_E_x : x ∉ E.fv) (dv_S_f : f ∉ S_cls.fv) (dv_S_u : u ∉ S_cls.fv)
    (dv_S_x : x ∉ S_cls.fv) (dv_f_u : f ≠ u) (dv_f_x : f ≠ x) :
    TAlphaWff
      [((nb095AlphaDummy291 D R S_cls E), (nb095AlphaDummy292 u S_cls f E)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy291 D R S_cls E))
          (synCnin (synCrn (Class.cv (nb095AlphaDummy000 D R S_cls E))) (synCin E
              (synCima (synCcnv (synCdif S_cls (synCid)))
                (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy291 D R S_cls E))
            (synCnin (synCrn (Class.cv (nb095AlphaDummy000 D R S_cls E))) (synCin E
                (synCima (synCcnv (synCdif S_cls (synCid)))
                  (synCsn (Class.cv (nb095AlphaDummy001 D R S_cls E)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy292 u S_cls f E))
          (synCnin (synCrn (Class.cv f)) (synCin E
              (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u))))))
        (Wff.neg (Wff.classMem (Class.cv (nb095AlphaDummy292 u S_cls f E))
            (synCnin (synCrn (Class.cv f)) (synCin E
                (synCima (synCcnv (synCdif S_cls (synCid))) (synCsn (Class.cv u)))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.reflOfClosed _ (synCvv) (by simp only [fv_syn_cvv])) <| TAlphaWff.classMem
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0030 x u D R S_cls f E))) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_295_ne_300 D R S_cls E)
                (nb095_alphaDummy_297_ne_302 f) <| TAlphaVar.there
                (nb095_alphaDummy_295_ne_299 D R S_cls E) (nb095_alphaDummy_297_ne_301 f) <|
              TAlphaVar.there (nb095_alphaDummy_295_ne_329 D R S_cls E)
                (nb095_alphaDummy_297_ne_330 f) <| TAlphaVar.there
                (nb095_alphaDummy_295_ne_303 D R S_cls E) (nb095_alphaDummy_297_ne_304 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv ∪
                    ((synCvv)).fv) (by decide))
                (freshVar_injective (((Class.cv f)).fv ∪ ((synCvv)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb095AlphaDummy296 D R S_cls E))).fv ∪ ((Class.cv
                    (nb095AlphaDummy295 D R S_cls E))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb095AlphaDummy298 f))).fv ∪ ((Class.cv
                    (nb095AlphaDummy297 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.cab (nb095SplitAlpha0031 x u D R S_cls f E)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_296 D R S_cls E) (nb095_alphaDummy_f_ne_298 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_295 D R S_cls E) (nb095_alphaDummy_f_ne_297 f) <|
      TAlphaVar.there (nb095_alphaDummy_000_ne_293 D R S_cls E)
        (nb095_alphaDummy_f_ne_294 u S_cls f E) <| TAlphaVar.there
        (nb095_alphaDummy_000_ne_291 D R S_cls E) (nb095_alphaDummy_f_ne_292 u S_cls f E) <|
      TAlphaVar.there (freshVar_injective ((R).fv ∪ (D).fv ∪ (S_cls).fv ∪ (E).fv) (by decide))
        dv_f_u <| TAlphaVar.there
        (freshVar_injective ((R).fv ∪ (D).fv ∪ (S_cls).fv ∪ (E).fv) (by decide)) dv_f_x <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfReflOn
        ([((nb095AlphaDummy337 D R S_cls E), (nb095AlphaDummy338 u S_cls E)), ((nb095AlphaDummy335 D
            R S_cls E), (nb095AlphaDummy336 u S_cls E)), ((nb095AlphaDummy293 D R S_cls E),
            (nb095AlphaDummy294 u S_cls f E)), ((nb095AlphaDummy291 D R S_cls E),
            (nb095AlphaDummy292 u S_cls f E)), ((nb095AlphaDummy001 D R S_cls E), u),
            ((nb095AlphaDummy002 D R S_cls E), x), ((nb095AlphaDummy000 D R S_cls E), f)])
        E (nb095FocusedRefl0003 x u D R S_cls f E dv_E_f dv_E_u dv_E_x)) <|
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
      TAlphaVar.there (nb095_alphaDummy_001_ne_293 D R S_cls E)
        (nb095_alphaDummy_u_ne_294 u S_cls f E) <| TAlphaVar.there
        (nb095_alphaDummy_001_ne_291 D R S_cls E) (nb095_alphaDummy_u_ne_292 u S_cls f E) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb095SplitAlpha0032 x u D R S_cls f E))) <|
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
          TAlphaVar.there
            (freshVar_injective (((synCcnv (synCdif S_cls (synCid)))).fv ∪ ((synCsn (Class.cv
                (nb095AlphaDummy001 D R S_cls E)))).fv) (by decide))
            (freshVar_injective (((synCcnv (synCdif S_cls (synCid)))).fv ∪ ((synCsn (Class.cv
                u))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy340 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy339 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy342 u S_cls))).fv ∪ ((Class.cv
                (nb095AlphaDummy341 u S_cls))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj (nb095SplitAlpha0033 x u D R S_cls f E) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <|
  TAlphaClass.reflOfReflOn
    ([((nb095AlphaDummy340 D R S_cls E), (nb095AlphaDummy342 u S_cls)), ((nb095AlphaDummy339 D R
        S_cls E), (nb095AlphaDummy341 u S_cls)), ((nb095AlphaDummy337 D R S_cls E),
        (nb095AlphaDummy338 u S_cls E)), ((nb095AlphaDummy335 D R S_cls E), (nb095AlphaDummy336 u
        S_cls E)), ((nb095AlphaDummy293 D R S_cls E), (nb095AlphaDummy294 u S_cls f E)),
        ((nb095AlphaDummy291 D R S_cls E), (nb095AlphaDummy292 u S_cls f E)), ((nb095AlphaDummy001 D
        R S_cls E), u), ((nb095AlphaDummy002 D R S_cls E), x), ((nb095AlphaDummy000 D R S_cls E),
        f)])
    (synCcnv (synCdif S_cls (synCid))) (nb095WppRefl0116 x u D R S_cls f E dv_S_f dv_S_u dv_S_x)

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0035`. -/
@[expose]
noncomputable def nb095SplitAlpha0035 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy300 D R S_cls E), (nb095AlphaDummy302 f)),
        ((nb095AlphaDummy299 D R S_cls E), (nb095AlphaDummy301 f)),
        ((nb095AlphaDummy329 D R S_cls E), (nb095AlphaDummy330 f)),
        ((nb095AlphaDummy303 D R S_cls E), (nb095AlphaDummy304 f)),
        ((nb095AlphaDummy296 D R S_cls E), (nb095AlphaDummy298 f)),
        ((nb095AlphaDummy295 D R S_cls E), (nb095AlphaDummy297 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy300 D R S_cls E))
          (Class.cv (nb095AlphaDummy295 D R S_cls E))) (Wff.neg
          (Wff.classEq (Class.cv (nb095AlphaDummy299 D R S_cls E))
            (synCun (synCphi (Class.cv (nb095AlphaDummy300 D R S_cls E)))
              (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy302 f))
          (Class.cv (nb095AlphaDummy297 f))) (Wff.neg
          (Wff.classEq (Class.cv (nb095AlphaDummy301 f))
            (synCun (synCphi (Class.cv (nb095AlphaDummy302 f))) (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb095_alphaDummy_295_ne_300 D R S_cls E) (nb095_alphaDummy_297_ne_302 f) <|
      TAlphaVar.there (nb095_alphaDummy_295_ne_299 D R S_cls E) (nb095_alphaDummy_297_ne_301 f) <|
      TAlphaVar.there (nb095_alphaDummy_295_ne_329 D R S_cls E) (nb095_alphaDummy_297_ne_330 f) <|
      TAlphaVar.there (nb095_alphaDummy_295_ne_303 D R S_cls E) (nb095_alphaDummy_297_ne_304 f) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy000 D R S_cls E))).fv ∪ ((synCvv)).fv) (by
            decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCvv)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb095AlphaDummy296 D R S_cls E))).fv ∪ ((Class.cv
            (nb095AlphaDummy295 D R S_cls E))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb095AlphaDummy298 f))).fv ∪ ((Class.cv (nb095AlphaDummy297
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_300_ne_307 D R S_cls E)
            (nb095_alphaDummy_302_ne_309 f) <| TAlphaVar.there
            (nb095_alphaDummy_300_ne_308 D R S_cls E) (nb095_alphaDummy_302_ne_310 f) <|
          TAlphaVar.there (nb095_alphaDummy_300_ne_333 D R S_cls E)
            (nb095_alphaDummy_302_ne_334 f) <| TAlphaVar.there
            (nb095_alphaDummy_300_ne_331 D R S_cls E) (nb095_alphaDummy_302_ne_332 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy300 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy302 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_307_ne_314 D R S_cls E)
                    (nb095_alphaDummy_309_ne_317 f) <| TAlphaVar.there
                    (nb095_alphaDummy_307_ne_313 D R S_cls E) (nb095_alphaDummy_309_ne_316 f) <|
                  TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
                    (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there
                            (nb095_alphaDummy_314_ne_321 D R S_cls E)
                            (nb095_alphaDummy_317_ne_322 f) <| TAlphaVar.there
                            (nb095_alphaDummy_314_ne_319 D R S_cls E)
                            (nb095_alphaDummy_317_ne_320 f) <| TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_315_ne_321 D R S_cls E)
                        (nb095_alphaDummy_318_ne_322 f) <| TAlphaVar.there
                        (nb095_alphaDummy_315_ne_319 D R S_cls E) (nb095_alphaDummy_318_ne_320 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_314_ne_325 D R S_cls E)
                    (nb095_alphaDummy_317_ne_326 f) <| TAlphaVar.there
                    (nb095_alphaDummy_314_ne_323 D R S_cls E) (nb095_alphaDummy_317_ne_324 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_315_ne_327 D R S_cls E)
                (nb095_alphaDummy_318_ne_328 f) <| TAlphaVar.there
                (nb095_alphaDummy_315_ne_323 D R S_cls E) (nb095_alphaDummy_318_ne_324 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
                (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
            (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
            (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired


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

/-- Checked nominal proof certificate identified upstream as `nb095_split_alpha_0036`. -/
@[expose]
noncomputable def nb095SplitAlpha0036 (x : Var) (u : Var) (D : Class) (R : Class)
    (S_cls : Class) (f : Var) (E : Class) :
    TAlphaWff
      [((nb095AlphaDummy303 D R S_cls E), (nb095AlphaDummy304 f)),
        ((nb095AlphaDummy296 D R S_cls E), (nb095AlphaDummy298 f)),
        ((nb095AlphaDummy295 D R S_cls E), (nb095AlphaDummy297 f)),
        ((nb095AlphaDummy001 D R S_cls E), u),
        ((nb095AlphaDummy002 D R S_cls E), x),
        ((nb095AlphaDummy000 D R S_cls E), f)]
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy303 D R S_cls E)) (synCcompl
            (Class.cab (nb095AlphaDummy299 D R S_cls E)
              (synWrex (nb095AlphaDummy300 D R S_cls E)
                (Class.cv (nb095AlphaDummy296 D R S_cls E))
                (Wff.classEq (Class.cv (nb095AlphaDummy299 D R S_cls E))
                  (synCphi (Class.cv (nb095AlphaDummy300 D R S_cls E)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy303 D R S_cls E)) (synCcompl
              (Class.cab (nb095AlphaDummy299 D R S_cls E)
                (synWrex (nb095AlphaDummy300 D R S_cls E)
                  (Class.cv (nb095AlphaDummy295 D R S_cls E))
                  (Wff.classEq (Class.cv (nb095AlphaDummy299 D R S_cls E))
                    (synCun (synCphi (Class.cv (nb095AlphaDummy300 D R S_cls E)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb095AlphaDummy304 f)) (synCcompl
            (Class.cab (nb095AlphaDummy301 f)
              (synWrex (nb095AlphaDummy302 f) (Class.cv (nb095AlphaDummy298 f))
                (Wff.classEq (Class.cv (nb095AlphaDummy301 f))
                  (synCphi (Class.cv (nb095AlphaDummy302 f)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb095AlphaDummy304 f)) (synCcompl
              (Class.cab (nb095AlphaDummy301 f)
                (synWrex (nb095AlphaDummy302 f) (Class.cv (nb095AlphaDummy297 f))
                  (Wff.classEq (Class.cv (nb095AlphaDummy301 f))
                    (synCun (synCphi (Class.cv (nb095AlphaDummy302 f)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_296_ne_300 D R S_cls E)
            (nb095_alphaDummy_298_ne_302 f) <| TAlphaVar.there
            (nb095_alphaDummy_296_ne_299 D R S_cls E) (nb095_alphaDummy_298_ne_301 f) <|
          TAlphaVar.there (nb095_alphaDummy_296_ne_305 D R S_cls E)
            (nb095_alphaDummy_298_ne_306 f) <| TAlphaVar.there
            (nb095_alphaDummy_296_ne_303 D R S_cls E) (nb095_alphaDummy_298_ne_304 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy296 D R S_cls E))).fv ∪ ((Class.cv
                (nb095AlphaDummy295 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy298 f))).fv ∪ ((Class.cv
                (nb095AlphaDummy297 f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_300_ne_307 D R S_cls E)
            (nb095_alphaDummy_302_ne_309 f) <| TAlphaVar.there
            (nb095_alphaDummy_300_ne_308 D R S_cls E) (nb095_alphaDummy_302_ne_310 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb095AlphaDummy300 D R S_cls E))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb095AlphaDummy302 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_307_ne_314 D R S_cls E)
                    (nb095_alphaDummy_309_ne_317 f) <| TAlphaVar.there
                    (nb095_alphaDummy_307_ne_313 D R S_cls E) (nb095_alphaDummy_309_ne_316 f) <|
                  TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
                    (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there
                            (nb095_alphaDummy_314_ne_321 D R S_cls E)
                            (nb095_alphaDummy_317_ne_322 f) <| TAlphaVar.there
                            (nb095_alphaDummy_314_ne_319 D R S_cls E)
                            (nb095_alphaDummy_317_ne_320 f) <| TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_315_ne_321 D R S_cls E)
                        (nb095_alphaDummy_318_ne_322 f) <| TAlphaVar.there
                        (nb095_alphaDummy_315_ne_319 D R S_cls E) (nb095_alphaDummy_318_ne_320 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb095_alphaDummy_314_ne_325 D R S_cls E)
                    (nb095_alphaDummy_317_ne_326 f) <| TAlphaVar.there
                    (nb095_alphaDummy_314_ne_323 D R S_cls E) (nb095_alphaDummy_317_ne_324 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb095AlphaDummy307 D R S_cls E))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb095AlphaDummy309 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb095_alphaDummy_315_ne_327 D R S_cls E)
                (nb095_alphaDummy_318_ne_328 f) <| TAlphaVar.there
                (nb095_alphaDummy_315_ne_323 D R S_cls E) (nb095_alphaDummy_318_ne_324 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
                (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
            (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb095_alphaDummy_307_ne_311 D R S_cls E)
            (nb095_alphaDummy_309_ne_312 f) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb095SplitAlpha0035 x u D R S_cls f E)))

theorem nb095_compact_fv_empty_0312 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy383 D R S_cls E) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb095_compact_fv_empty_0313 (f : Var) :
    (nb095AlphaDummy384 f) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb095_compact_fv_empty_0314 (D : Class) (R : Class) (S_cls : Class) (E : Class) :
    (nb095AlphaDummy381 D R S_cls E) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem

theorem nb095_compact_fv_empty_0315 (f : Var) :
    (nb095AlphaDummy382 f) ∉ (∅ : Finset Var) :=
  by
  intro hmem
  cases hmem


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
