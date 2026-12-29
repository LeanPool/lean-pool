/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C090C001Block024

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C090C001Part072`. -/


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

theorem nb090_alphaDummy_504_ne_507 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy507 A) := by
  unfold nb090AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0514 A) 0)

theorem nb090_alphaDummy_506_ne_508 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy508 h) := by
  unfold nb090AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0515 h) 0)

theorem nb090_alphaDummy_503_ne_507 (A : Class) :
    (nb090AlphaDummy503 A) ≠ (nb090AlphaDummy507 A) := by
  unfold nb090AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0512 A) 0)

theorem nb090_alphaDummy_505_ne_508 (h : Var) :
    (nb090AlphaDummy505 h) ≠ (nb090AlphaDummy508 h) := by
  unfold nb090AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0513 h) 0)

theorem nb090_alphaDummy_504_ne_510 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy510 A) := by
  unfold nb090AlphaDummy510
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0544 A) 1)

theorem nb090_alphaDummy_506_ne_512 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy512 h) := by
  unfold nb090AlphaDummy512
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0546 h) 1)

theorem nb090_alphaDummy_504_ne_509 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy509 A) := by
  unfold nb090AlphaDummy509
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0544 A) 0)

theorem nb090_alphaDummy_506_ne_511 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy511 h) := by
  unfold nb090AlphaDummy511
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0546 h) 0)

theorem nb090_alphaDummy_504_ne_539 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy539 A) := by
  unfold nb090AlphaDummy539
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0548 A) 0)

theorem nb090_alphaDummy_506_ne_540 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy540 h) := by
  unfold nb090AlphaDummy540
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0549 h) 0)

theorem nb090_alphaDummy_504_ne_513 (A : Class) :
    (nb090AlphaDummy504 A) ≠ (nb090AlphaDummy513 A) := by
  unfold nb090AlphaDummy513
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0545 A) 0)

theorem nb090_alphaDummy_506_ne_514 (h : Var) :
    (nb090AlphaDummy506 h) ≠ (nb090AlphaDummy514 h) := by
  unfold nb090AlphaDummy514
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0547 h) 0)

theorem nb090_alphaDummy_503_ne_546 (A : Class) :
    (nb090AlphaDummy503 A) ≠ (nb090AlphaDummy546 A) := by
  unfold nb090AlphaDummy546
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0582 A) 1)

theorem nb090_alphaDummy_505_ne_548 (h : Var) :
    (nb090AlphaDummy505 h) ≠ (nb090AlphaDummy548 h) := by
  unfold nb090AlphaDummy548
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0584 h) 1)

theorem nb090_alphaDummy_503_ne_545 (A : Class) :
    (nb090AlphaDummy503 A) ≠ (nb090AlphaDummy545 A) := by
  unfold nb090AlphaDummy545
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0582 A) 0)

theorem nb090_alphaDummy_505_ne_547 (h : Var) :
    (nb090AlphaDummy505 h) ≠ (nb090AlphaDummy547 h) := by
  unfold nb090AlphaDummy547
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0584 h) 0)

theorem nb090_alphaDummy_503_ne_575 (A : Class) :
    (nb090AlphaDummy503 A) ≠ (nb090AlphaDummy575 A) := by
  unfold nb090AlphaDummy575
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0586 A) 0)

theorem nb090_alphaDummy_505_ne_576 (h : Var) :
    (nb090AlphaDummy505 h) ≠ (nb090AlphaDummy576 h) := by
  unfold nb090AlphaDummy576
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0587 h) 0)

theorem nb090_alphaDummy_503_ne_549 (A : Class) :
    (nb090AlphaDummy503 A) ≠ (nb090AlphaDummy549 A) := by
  unfold nb090AlphaDummy549
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0583 A) 0)

theorem nb090_alphaDummy_505_ne_550 (h : Var) :
    (nb090AlphaDummy505 h) ≠ (nb090AlphaDummy550 h) := by
  unfold nb090AlphaDummy550
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0585 h) 0)

theorem nb090_alphaDummy_000_ne_504 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy504 A) := by
  unfold nb090AlphaDummy504
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0602 A) 1)

theorem nb090_alphaDummy_h_ne_506 (h : Var) : h ≠ (nb090AlphaDummy506 h) := by
  unfold nb090AlphaDummy506
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0603 h) 1)

theorem nb090_alphaDummy_000_ne_503 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy503 A) := by
  unfold nb090AlphaDummy503
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0602 A) 0)

theorem nb090_alphaDummy_h_ne_505 (h : Var) : h ≠ (nb090AlphaDummy505 h) := by
  unfold nb090AlphaDummy505
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0603 h) 0)

theorem nb090_alphaDummy_000_ne_507 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy507 A) := by
  unfold nb090AlphaDummy507
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0600 A) 0)

theorem nb090_alphaDummy_h_ne_508 (h : Var) : h ≠ (nb090AlphaDummy508 h) := by
  unfold nb090AlphaDummy508
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0601 h) 0)

theorem nb090_alphaDummy_000_ne_425 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy425 A) := by
  unfold nb090AlphaDummy425
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0596 A) 2)

theorem nb090_alphaDummy_h_ne_428 (h : Var) : h ≠ (nb090AlphaDummy428 h) := by
  unfold nb090AlphaDummy428
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0598 h) 2)

theorem nb090_alphaDummy_000_ne_424 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy424 A) := by
  unfold nb090AlphaDummy424
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0596 A) 1)

theorem nb090_alphaDummy_h_ne_427 (h : Var) : h ≠ (nb090AlphaDummy427 h) := by
  unfold nb090AlphaDummy427
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0598 h) 1)

theorem nb090_alphaDummy_000_ne_423 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy423 A) := by
  unfold nb090AlphaDummy423
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0596 A) 0)

theorem nb090_alphaDummy_h_ne_426 (h : Var) : h ≠ (nb090AlphaDummy426 h) := by
  unfold nb090AlphaDummy426
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0598 h) 0)

theorem nb090_alphaDummy_000_ne_429 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy429 A) := by
  unfold nb090AlphaDummy429
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0597 A) 0)

theorem nb090_alphaDummy_h_ne_430 (h : Var) : h ≠ (nb090AlphaDummy430 h) := by
  unfold nb090AlphaDummy430
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0599 h) 0)

theorem nb090_alphaDummy_000_ne_421 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy421 A) := by
  unfold nb090AlphaDummy421
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0594 A) 0)

theorem nb090_alphaDummy_h_ne_422 (h : Var) : h ≠ (nb090AlphaDummy422 h) := by
  unfold nb090AlphaDummy422
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0595 h) 0)

theorem nb090_alphaDummy_000_ne_419 (A : Class) :
    (nb090AlphaDummy000 A) ≠ (nb090AlphaDummy419 A) := by
  unfold nb090AlphaDummy419
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0592 A) 0)

theorem nb090_alphaDummy_h_ne_420 (h : Var) : h ≠ (nb090AlphaDummy420 h) := by
  unfold nb090AlphaDummy420
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0593 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0050`. -/
@[expose]
noncomputable def nb090SplitAlpha0050 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy504 A), (nb090AlphaDummy506 h)),
        ((nb090AlphaDummy503 A), (nb090AlphaDummy505 h)),
        ((nb090AlphaDummy507 A), (nb090AlphaDummy508 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classEq (Class.cv (nb090AlphaDummy507 A))
          (synCop (Class.cv (nb090AlphaDummy503 A)) (Class.cv (nb090AlphaDummy504 A))))
        (Wff.neg (synWbr (Class.cv (nb090AlphaDummy504 A))
            (synCcnv (Class.cv (nb090AlphaDummy000 A)))
            (Class.cv (nb090AlphaDummy503 A)))))
      (Wff.imp (Wff.classEq (Class.cv (nb090AlphaDummy508 h))
          (synCop (Class.cv (nb090AlphaDummy505 h)) (Class.cv (nb090AlphaDummy506 h))))
        (Wff.neg (synWbr (Class.cv (nb090AlphaDummy506 h)) (synCcnv (Class.cv h))
            (Class.cv (nb090AlphaDummy505 h))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb090_alphaDummy_504_ne_507 A))
            (Ne.symm (nb090_alphaDummy_506_ne_508 h)) <| TAlphaVar.there
            (Ne.symm (nb090_alphaDummy_503_ne_507 A)) (Ne.symm (nb090_alphaDummy_505_ne_508 h)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0042 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_510 A) (nb090_alphaDummy_506_ne_512 h) <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_509 A) (nb090_alphaDummy_506_ne_511 h) <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_539 A) (nb090_alphaDummy_506_ne_540 h) <|
          TAlphaVar.there (nb090_alphaDummy_504_ne_513 A) (nb090_alphaDummy_506_ne_514 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy503 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy504 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy505 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy506 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0043 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0044 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_546 A) (nb090_alphaDummy_505_ne_548 h) <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_545 A) (nb090_alphaDummy_505_ne_547 h) <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_575 A) (nb090_alphaDummy_505_ne_576 h) <|
          TAlphaVar.there (nb090_alphaDummy_503_ne_549 A) (nb090_alphaDummy_505_ne_550 h) <|
          TAlphaVar.there
            (freshVar_injective (((synCcnv (Class.cv (nb090AlphaDummy000 A)))).fv) (by decide))
            (freshVar_injective (((synCcnv (Class.cv h))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb090AlphaDummy504 A))).fv ∪ ((Class.cv
                (nb090AlphaDummy503 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb090AlphaDummy506 h))).fv ∪ ((Class.cv
                (nb090AlphaDummy505 h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0045 v u A h))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0046 v u A h))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0047 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0048 v u A h))) <|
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
          TAlphaWff.neg (TAlphaWff.neg (nb090SplitAlpha0049 v u A h))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])) <| TAlphaClass.cv <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_130 A) (nb090_alphaDummy_h_ne_132 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_129 A) (nb090_alphaDummy_h_ne_131 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_133 A) (nb090_alphaDummy_h_ne_134 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_504 A) (nb090_alphaDummy_h_ne_506 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_503 A) (nb090_alphaDummy_h_ne_505 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_507 A) (nb090_alphaDummy_h_ne_508 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_425 A) (nb090_alphaDummy_h_ne_428 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_424 A) (nb090_alphaDummy_h_ne_427 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_423 A) (nb090_alphaDummy_h_ne_426 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_429 A) (nb090_alphaDummy_h_ne_430 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_421 A) (nb090_alphaDummy_h_ne_422 h) <|
  TAlphaVar.there (nb090_alphaDummy_000_ne_419 A) (nb090_alphaDummy_h_ne_420 h) <|
  TAlphaVar.here _ _ _


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part073`. -/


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

theorem nb090_alphaDummy_425_ne_582 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy582 A) := by
  unfold nb090AlphaDummy582
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0604 A) 1)

theorem nb090_alphaDummy_428_ne_584 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy584 h) := by
  unfold nb090AlphaDummy584
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0606 h) 1)

theorem nb090_alphaDummy_425_ne_581 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy581 A) := by
  unfold nb090AlphaDummy581
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0604 A) 0)

theorem nb090_alphaDummy_428_ne_583 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy583 h) := by
  unfold nb090AlphaDummy583
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0606 h) 0)

theorem nb090_alphaDummy_425_ne_587 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy587 A) := by
  unfold nb090AlphaDummy587
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0608 A) 0)

theorem nb090_alphaDummy_428_ne_588 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy588 h) := by
  unfold nb090AlphaDummy588
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0609 h) 0)

theorem nb090_alphaDummy_425_ne_585 (A : Class) :
    (nb090AlphaDummy425 A) ≠ (nb090AlphaDummy585 A) := by
  unfold nb090AlphaDummy585
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0605 A) 0)

theorem nb090_alphaDummy_428_ne_586 (h : Var) :
    (nb090AlphaDummy428 h) ≠ (nb090AlphaDummy586 h) := by
  unfold nb090AlphaDummy586
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0607 h) 0)

theorem nb090_alphaDummy_582_ne_589 (A : Class) :
    (nb090AlphaDummy582 A) ≠ (nb090AlphaDummy589 A) := by
  unfold nb090AlphaDummy589
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0610 A) 0)

theorem nb090_alphaDummy_584_ne_591 (h : Var) :
    (nb090AlphaDummy584 h) ≠ (nb090AlphaDummy591 h) := by
  unfold nb090AlphaDummy591
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0611 h) 0)

theorem nb090_alphaDummy_582_ne_590 (A : Class) :
    (nb090AlphaDummy582 A) ≠ (nb090AlphaDummy590 A) := by
  unfold nb090AlphaDummy590
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0610 A) 1)

theorem nb090_alphaDummy_584_ne_592 (h : Var) :
    (nb090AlphaDummy584 h) ≠ (nb090AlphaDummy592 h) := by
  unfold nb090AlphaDummy592
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0611 h) 1)

theorem nb090_alphaDummy_589_ne_596 (A : Class) :
    (nb090AlphaDummy589 A) ≠ (nb090AlphaDummy596 A) := by
  unfold nb090AlphaDummy596
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0614 A) 1)

theorem nb090_alphaDummy_591_ne_599 (h : Var) :
    (nb090AlphaDummy591 h) ≠ (nb090AlphaDummy599 h) := by
  unfold nb090AlphaDummy599
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0615 h) 1)

theorem nb090_alphaDummy_589_ne_595 (A : Class) :
    (nb090AlphaDummy589 A) ≠ (nb090AlphaDummy595 A) := by
  unfold nb090AlphaDummy595
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0614 A) 0)

theorem nb090_alphaDummy_591_ne_598 (h : Var) :
    (nb090AlphaDummy591 h) ≠ (nb090AlphaDummy598 h) := by
  unfold nb090AlphaDummy598
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0615 h) 0)

theorem nb090_alphaDummy_589_ne_593 (A : Class) :
    (nb090AlphaDummy589 A) ≠ (nb090AlphaDummy593 A) := by
  unfold nb090AlphaDummy593
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0612 A) 0)

theorem nb090_alphaDummy_591_ne_594 (h : Var) :
    (nb090AlphaDummy591 h) ≠ (nb090AlphaDummy594 h) := by
  unfold nb090AlphaDummy594
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0613 h) 0)

theorem nb090_alphaDummy_596_ne_603 (A : Class) :
    (nb090AlphaDummy596 A) ≠ (nb090AlphaDummy603 A) := by
  unfold nb090AlphaDummy603
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0618 A) 0)

theorem nb090_alphaDummy_599_ne_604 (h : Var) :
    (nb090AlphaDummy599 h) ≠ (nb090AlphaDummy604 h) := by
  unfold nb090AlphaDummy604
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0619 h) 0)

theorem nb090_alphaDummy_596_ne_601 (A : Class) :
    (nb090AlphaDummy596 A) ≠ (nb090AlphaDummy601 A) := by
  unfold nb090AlphaDummy601
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0616 A) 0)

theorem nb090_alphaDummy_599_ne_602 (h : Var) :
    (nb090AlphaDummy599 h) ≠ (nb090AlphaDummy602 h) := by
  unfold nb090AlphaDummy602
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0617 h) 0)

theorem nb090_alphaDummy_597_ne_603 (A : Class) :
    (nb090AlphaDummy597 A) ≠ (nb090AlphaDummy603 A) := by
  unfold nb090AlphaDummy603
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0622 A) 0)

theorem nb090_alphaDummy_600_ne_604 (h : Var) :
    (nb090AlphaDummy600 h) ≠ (nb090AlphaDummy604 h) := by
  unfold nb090AlphaDummy604
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0623 h) 0)

theorem nb090_alphaDummy_597_ne_601 (A : Class) :
    (nb090AlphaDummy597 A) ≠ (nb090AlphaDummy601 A) := by
  unfold nb090AlphaDummy601
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0620 A) 0)

theorem nb090_alphaDummy_600_ne_602 (h : Var) :
    (nb090AlphaDummy600 h) ≠ (nb090AlphaDummy602 h) := by
  unfold nb090AlphaDummy602
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0621 h) 0)

theorem nb090_alphaDummy_596_ne_607 (A : Class) :
    (nb090AlphaDummy596 A) ≠ (nb090AlphaDummy607 A) := by
  unfold nb090AlphaDummy607
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0626 A) 0)

theorem nb090_alphaDummy_599_ne_608 (h : Var) :
    (nb090AlphaDummy599 h) ≠ (nb090AlphaDummy608 h) := by
  unfold nb090AlphaDummy608
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0627 h) 0)

theorem nb090_alphaDummy_596_ne_605 (A : Class) :
    (nb090AlphaDummy596 A) ≠ (nb090AlphaDummy605 A) := by
  unfold nb090AlphaDummy605
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0624 A) 0)

theorem nb090_alphaDummy_599_ne_606 (h : Var) :
    (nb090AlphaDummy599 h) ≠ (nb090AlphaDummy606 h) := by
  unfold nb090AlphaDummy606
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0625 h) 0)

theorem nb090_alphaDummy_597_ne_609 (A : Class) :
    (nb090AlphaDummy597 A) ≠ (nb090AlphaDummy609 A) := by
  unfold nb090AlphaDummy609
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0630 A) 0)

theorem nb090_alphaDummy_600_ne_610 (h : Var) :
    (nb090AlphaDummy600 h) ≠ (nb090AlphaDummy610 h) := by
  unfold nb090AlphaDummy610
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0631 h) 0)

theorem nb090_alphaDummy_597_ne_605 (A : Class) :
    (nb090AlphaDummy597 A) ≠ (nb090AlphaDummy605 A) := by
  unfold nb090AlphaDummy605
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0628 A) 0)

theorem nb090_alphaDummy_600_ne_606 (h : Var) :
    (nb090AlphaDummy600 h) ≠ (nb090AlphaDummy606 h) := by
  unfold nb090AlphaDummy606
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0629 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0051`. -/
@[expose]
noncomputable def nb090SplitAlpha0051 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy587 A), (nb090AlphaDummy588 h)),
        ((nb090AlphaDummy585 A), (nb090AlphaDummy586 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy587 A))
          (Class.cab (nb090AlphaDummy581 A)
            (synWrex (nb090AlphaDummy582 A) (Class.cv (nb090AlphaDummy425 A))
              (Wff.classEq (Class.cv (nb090AlphaDummy581 A))
                (synCphi (Class.cv (nb090AlphaDummy582 A))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy587 A))
            (Class.cab (nb090AlphaDummy581 A)
              (synWrex (nb090AlphaDummy582 A) (Class.cv (nb090AlphaDummy425 A))
                (Wff.classEq (Class.cv (nb090AlphaDummy581 A))
                  (synCphi (Class.cv (nb090AlphaDummy582 A)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy588 h))
          (Class.cab (nb090AlphaDummy583 h)
            (synWrex (nb090AlphaDummy584 h) (Class.cv (nb090AlphaDummy428 h))
              (Wff.classEq (Class.cv (nb090AlphaDummy583 h))
                (synCphi (Class.cv (nb090AlphaDummy584 h))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy588 h))
            (Class.cab (nb090AlphaDummy583 h)
              (synWrex (nb090AlphaDummy584 h) (Class.cv (nb090AlphaDummy428 h))
                (Wff.classEq (Class.cv (nb090AlphaDummy583 h))
                  (synCphi (Class.cv (nb090AlphaDummy584 h))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_582 A) (nb090_alphaDummy_428_ne_584 h) <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_581 A) (nb090_alphaDummy_428_ne_583 h) <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_587 A) (nb090_alphaDummy_428_ne_588 h) <|
      TAlphaVar.there (nb090_alphaDummy_425_ne_585 A) (nb090_alphaDummy_428_ne_586 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy425 A))).fv ∪ ((Class.cv (nb090AlphaDummy424
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy428 h))).fv ∪ ((Class.cv (nb090AlphaDummy427
            h))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_589 A) (nb090_alphaDummy_584_ne_591 h) <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_590 A) (nb090_alphaDummy_584_ne_592 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy582 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy584 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_596 A) (nb090_alphaDummy_591_ne_599 h) <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_595 A) (nb090_alphaDummy_591_ne_598 h) <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_596_ne_603 A)
                        (nb090_alphaDummy_599_ne_604 h) <| TAlphaVar.there
                        (nb090_alphaDummy_596_ne_601 A) (nb090_alphaDummy_599_ne_602 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_597_ne_603 A) (nb090_alphaDummy_600_ne_604 h) <|
                  TAlphaVar.there (nb090_alphaDummy_597_ne_601 A) (nb090_alphaDummy_600_ne_602 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_596_ne_607 A) (nb090_alphaDummy_599_ne_608 h) <|
              TAlphaVar.there (nb090_alphaDummy_596_ne_605 A) (nb090_alphaDummy_599_ne_606 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_597_ne_609 A) (nb090_alphaDummy_600_ne_610 h) <|
          TAlphaVar.there (nb090_alphaDummy_597_ne_605 A) (nb090_alphaDummy_600_ne_606 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C090C001Part074`. -/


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

theorem nb090_alphaDummy_582_ne_615 (A : Class) :
    (nb090AlphaDummy582 A) ≠ (nb090AlphaDummy615 A) := by
  unfold nb090AlphaDummy615
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0640 A) 0)

theorem nb090_alphaDummy_584_ne_616 (h : Var) :
    (nb090AlphaDummy584 h) ≠ (nb090AlphaDummy616 h) := by
  unfold nb090AlphaDummy616
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0641 h) 0)

theorem nb090_alphaDummy_582_ne_613 (A : Class) :
    (nb090AlphaDummy582 A) ≠ (nb090AlphaDummy613 A) := by
  unfold nb090AlphaDummy613
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0638 A) 0)

theorem nb090_alphaDummy_584_ne_614 (h : Var) :
    (nb090AlphaDummy584 h) ≠ (nb090AlphaDummy614 h) := by
  unfold nb090AlphaDummy614
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb090_support_mem_0639 h) 0)

/-- Checked nominal proof certificate identified upstream as `nb090_split_alpha_0052`. -/
@[expose]
noncomputable def nb090SplitAlpha0052 (v : Var) (u : Var) (A : Class) (h : Var) :
    TAlphaWff
      [((nb090AlphaDummy615 A), (nb090AlphaDummy616 h)),
        ((nb090AlphaDummy613 A), (nb090AlphaDummy614 h)),
        ((nb090AlphaDummy582 A), (nb090AlphaDummy584 h)),
        ((nb090AlphaDummy581 A), (nb090AlphaDummy583 h)),
        ((nb090AlphaDummy611 A), (nb090AlphaDummy612 h)),
        ((nb090AlphaDummy585 A), (nb090AlphaDummy586 h)),
        ((nb090AlphaDummy425 A), (nb090AlphaDummy428 h)),
        ((nb090AlphaDummy424 A), (nb090AlphaDummy427 h)),
        ((nb090AlphaDummy423 A), (nb090AlphaDummy426 h)),
        ((nb090AlphaDummy429 A), (nb090AlphaDummy430 h)),
        ((nb090AlphaDummy421 A), (nb090AlphaDummy422 h)),
        ((nb090AlphaDummy419 A), (nb090AlphaDummy420 h)),
        ((nb090AlphaDummy000 A), h), ((nb090AlphaDummy002 A), v),
        ((nb090AlphaDummy001 A), u),
        ((nb090AlphaDummy003 A), (nb090AlphaDummy004 v u A h))]
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy615 A))
          (synCphi (Class.cv (nb090AlphaDummy582 A)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy615 A))
            (synCphi (Class.cv (nb090AlphaDummy582 A))))))
      (Wff.imp (Wff.classMem (Class.cv (nb090AlphaDummy616 h))
          (synCphi (Class.cv (nb090AlphaDummy584 h)))) (Wff.neg
          (Wff.classMem (Class.cv (nb090AlphaDummy616 h))
            (synCphi (Class.cv (nb090AlphaDummy584 h)))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_589 A) (nb090_alphaDummy_584_ne_591 h) <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_590 A) (nb090_alphaDummy_584_ne_592 h) <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_615 A) (nb090_alphaDummy_584_ne_616 h) <|
      TAlphaVar.there (nb090_alphaDummy_582_ne_613 A) (nb090_alphaDummy_584_ne_614 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb090AlphaDummy582 A))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb090AlphaDummy584 h))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_596 A) (nb090_alphaDummy_591_ne_599 h) <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_595 A) (nb090_alphaDummy_591_ne_598 h) <|
              TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb090_alphaDummy_596_ne_603 A)
                        (nb090_alphaDummy_599_ne_604 h) <| TAlphaVar.there
                        (nb090_alphaDummy_596_ne_601 A) (nb090_alphaDummy_599_ne_602 h) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb090_alphaDummy_597_ne_603 A) (nb090_alphaDummy_600_ne_604 h) <|
                  TAlphaVar.there (nb090_alphaDummy_597_ne_601 A) (nb090_alphaDummy_600_ne_602 h) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb090_alphaDummy_596_ne_607 A) (nb090_alphaDummy_599_ne_608 h) <|
              TAlphaVar.there (nb090_alphaDummy_596_ne_605 A) (nb090_alphaDummy_599_ne_606 h) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb090AlphaDummy589 A))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb090AlphaDummy591 h))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_597_ne_609 A) (nb090_alphaDummy_600_ne_610 h) <|
          TAlphaVar.there (nb090_alphaDummy_597_ne_605 A) (nb090_alphaDummy_600_ne_606 h) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there (nb090_alphaDummy_589_ne_593 A) (nb090_alphaDummy_591_ne_594 h) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
