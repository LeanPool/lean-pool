/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4C087C001Part003

/-! NF weak partition development: NAR4C087C001Part004. -/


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

theorem nb087_alphaDummy_000_ne_009 (A B C R : Class) :
    (nb087AlphaDummy000 A B C R) ≠ (nb087AlphaDummy009 A B C R) := by
  unfold nb087AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0006 A B C R) 0)

theorem nb087_alphaDummy_d_ne_010 (d : Var) : d ≠ (nb087AlphaDummy010 d) := by
  unfold nb087AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0007 d) 0)

theorem nb087_alphaDummy_000_ne_002 (A B C R : Class) :
    (nb087AlphaDummy000 A B C R) ≠ (nb087AlphaDummy002 A B C R) := by
  unfold nb087AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0000 A B C R) 1)

theorem nb087_alphaDummy_d_ne_004 (C : Class) (d : Var) : d ≠ (nb087AlphaDummy004 C d) := by
  unfold nb087AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0002 C d) 1)

theorem nb087_alphaDummy_000_ne_001 (A B C R : Class) :
    (nb087AlphaDummy000 A B C R) ≠ (nb087AlphaDummy001 A B C R) := by
  unfold nb087AlphaDummy001
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0000 A B C R) 0)

theorem nb087_alphaDummy_d_ne_003 (C : Class) (d : Var) : d ≠ (nb087AlphaDummy003 C d) := by
  unfold nb087AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0002 C d) 0)

theorem nb087_alphaDummy_000_ne_007 (A B C R : Class) :
    (nb087AlphaDummy000 A B C R) ≠ (nb087AlphaDummy007 A B C R) := by
  unfold nb087AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0004 A B C R) 0)

theorem nb087_alphaDummy_d_ne_008 (C : Class) (d : Var) : d ≠ (nb087AlphaDummy008 C d) := by
  unfold nb087AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0005 C d) 0)

theorem nb087_alphaDummy_000_ne_005 (A B C R : Class) :
    (nb087AlphaDummy000 A B C R) ≠ (nb087AlphaDummy005 A B C R) := by
  unfold nb087AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0001 A B C R) 0)

theorem nb087_alphaDummy_d_ne_006 (C : Class) (d : Var) : d ≠ (nb087AlphaDummy006 C d) := by
  unfold nb087AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb087_support_mem_0003 C d) 0)

/-- Checked nominal proof certificate identified upstream as `nominal_df_fdrowfib`. -/
@[expose]
noncomputable def nominalDfFdrowfib (A : Class) (B : Class) (C : Class) (R : Class)
    (d : Var) (__dv_A_B : Disjoint A.fv B.fv) (__dv_A_C : Disjoint A.fv C.fv)
    (__dv_A_R : Disjoint A.fv R.fv) (dv_A_d : d ∉ A.fv) (__dv_B_C : Disjoint B.fv C.fv)
    (__dv_B_R : Disjoint B.fv R.fv) (dv_B_d : d ∉ B.fv) (__dv_C_R : Disjoint C.fv R.fv)
    (dv_C_d : d ∉ C.fv) (dv_R_d : d ∉ R.fv) :
    Nominal.NPrf
      (.classEq (synCfdrowfib R A B C)
        (.cab d (.classMem (synCop (synCsn (.cv d)) C) (synCfdrowrel R A B)))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.classMem
      (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.ex <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (nb087_alphaDummy_000_ne_009 A B C R)
                  (nb087_alphaDummy_d_ne_010 d) <| TAlphaVar.there
                  (nb087_alphaDummy_000_ne_002 A B C R) (nb087_alphaDummy_d_ne_004 C d) <|
                TAlphaVar.there (nb087_alphaDummy_000_ne_001 A B C R)
                  (nb087_alphaDummy_d_ne_003 C d) <| TAlphaVar.there
                  (nb087_alphaDummy_000_ne_007 A B C R) (nb087_alphaDummy_d_ne_008 C d) <|
                TAlphaVar.there (nb087_alphaDummy_000_ne_005 A B C R)
                  (nb087_alphaDummy_d_ne_006 C d) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
              (TAlphaClass.cv <| TAlphaVar.there
                  (freshVar_injective (((synCsn (Class.cv (nb087AlphaDummy000 A B C R)))).fv ∪
                      (C).fv) (by decide))
                  (freshVar_injective (((synCsn (Class.cv d))).fv ∪ (C).fv) (by decide)) <|
                TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (nb087_alphaDummy_002_ne_011 A B C R)
                  (nb087_alphaDummy_004_ne_013 C d) <| TAlphaVar.there
                  (nb087_alphaDummy_002_ne_012 A B C R) (nb087_alphaDummy_004_ne_014 C d) <|
                TAlphaVar.here _ _ _) <| TAlphaWff.classEq
              (TAlphaClass.cv <| TAlphaVar.there
                  (freshVar_injective (((Class.cv (nb087AlphaDummy002 A B C R))).fv) (by decide))
                  (freshVar_injective (((Class.cv (nb087AlphaDummy004 C d))).fv) (by decide)) <|
                TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
              (TAlphaWff.neg <| TAlphaWff.conj
                  (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                    TAlphaWff.ex <| TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                        TAlphaClass.cv <| TAlphaVar.there (nb087_alphaDummy_011_ne_018 A B C R)
                          (nb087_alphaDummy_013_ne_021 C d) <| TAlphaVar.there
                          (nb087_alphaDummy_011_ne_017 A B C R) (nb087_alphaDummy_013_ne_020 C d) <|
                        TAlphaVar.there (nb087_alphaDummy_011_ne_015 A B C R)
                          (nb087_alphaDummy_013_ne_016 C d) <| TAlphaVar.here _ _ _) <|
                    TAlphaWff.ex <| TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                        TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
                    TAlphaWff.conj
                      (TAlphaWff.classEq
                          (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                            TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                                TAlphaClass.cv <| TAlphaVar.there
                                  (nb087_alphaDummy_018_ne_025 A B C R)
                                  (nb087_alphaDummy_021_ne_026 C d) <| TAlphaVar.there
                                  (nb087_alphaDummy_018_ne_023 A B C R)
                                  (nb087_alphaDummy_021_ne_024 C d) <| TAlphaVar.there
                                  (freshVar_injective (((Class.cv (nb087AlphaDummy011 A B C R))).fv
                                      ∪ ((synC1c)).fv) (by decide))
                                  (freshVar_injective (((Class.cv (nb087AlphaDummy013 C d))).fv ∪
                                      ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                            TAlphaClass.cv <| TAlphaVar.there (nb087_alphaDummy_019_ne_025 A B C R)
                              (nb087_alphaDummy_022_ne_026 C d) <| TAlphaVar.there
                              (nb087_alphaDummy_019_ne_023 A B C R)
                              (nb087_alphaDummy_022_ne_024 C d) <| TAlphaVar.here _ _ _) <|
                        TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
                    TAlphaWff.classEq
                      (TAlphaClass.cv <| TAlphaVar.there
                          (freshVar_injective (((Class.cv (nb087AlphaDummy011 A B C R))).fv ∪
                              ((synC1c)).fv) (by decide))
                          (freshVar_injective (((Class.cv (nb087AlphaDummy013 C d))).fv ∪
                              ((synC1c)).fv) (by decide)) <| TAlphaVar.there
                          (freshVar_injective (((Class.cv (nb087AlphaDummy011 A B C R))).fv ∪
                              ((synC1c)).fv) (by decide))
                          (freshVar_injective (((Class.cv (nb087AlphaDummy013 C d))).fv ∪
                              ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                    TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                        TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                        TAlphaClass.cv <| TAlphaVar.there (nb087_alphaDummy_018_ne_029 A B C R)
                          (nb087_alphaDummy_021_ne_030 C d) <| TAlphaVar.there
                          (nb087_alphaDummy_018_ne_027 A B C R) (nb087_alphaDummy_021_ne_028 C d) <|
                        TAlphaVar.there
                          (freshVar_injective (((Class.cv (nb087AlphaDummy011 A B C R))).fv ∪
                              ((synC1c)).fv) (by decide))
                          (freshVar_injective (((Class.cv (nb087AlphaDummy013 C d))).fv ∪
                              ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                    TAlphaWff.neg <| TAlphaWff.conjSelf <|
                    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                    TAlphaVar.there (nb087_alphaDummy_019_ne_031 A B C R)
                      (nb087_alphaDummy_022_ne_032 C d) <| TAlphaVar.there
                      (nb087_alphaDummy_019_ne_027 A B C R) (nb087_alphaDummy_022_ne_028 C d) <|
                    TAlphaVar.here _ _ _) <| TAlphaWff.classMem
                  (TAlphaClass.cv <| TAlphaVar.there (nb087_alphaDummy_011_ne_015 A B C R)
                      (nb087_alphaDummy_013_ne_016 C d) <| TAlphaVar.here _ _ _) <|
                TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
              (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                TAlphaVar.there (nb087_alphaDummy_011_ne_015 A B C R)
                  (nb087_alphaDummy_013_ne_016 C d) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
            TAlphaWff.classMem
              (TAlphaClass.cv <| TAlphaVar.there (nb087_alphaDummy_011_ne_015 A B C R)
                  (nb087_alphaDummy_013_ne_016 C d) <| TAlphaVar.here _ _ _) <|
            TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (nb087SplitAlpha0000 A B C R d dv_C_d))) <|
    TAlphaClass.reflOfReflOn [((nb087AlphaDummy000 A B C R), d)] (synCfdrowrel R A B)
      (nb087WppRefl0007 A B C R d dv_A_d dv_B_d dv_R_d)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
