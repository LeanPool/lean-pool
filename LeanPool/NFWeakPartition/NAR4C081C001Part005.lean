/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4C081C001Part004

/-! NF weak partition development: NAR4C081C001Part005. -/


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

theorem nb081_alphaDummy_001_ne_002 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy002 A) := by
  unfold nb081AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0002 A) 0)

theorem nb081_alphaDummy_y_ne_003 (x y : Var) (A : Class) : y ≠ (nb081AlphaDummy003 x y A) := by
  unfold nb081AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0003 x y A) 0)

theorem nb081_alphaDummy_000_ne_002 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy002 A) := by
  unfold nb081AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0000 A) 0)

theorem nb081_alphaDummy_x_ne_003 (x y : Var) (A : Class) : x ≠ (nb081AlphaDummy003 x y A) := by
  unfold nb081AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0001 x y A) 0)

theorem nb081_alphaDummy_000_ne_005 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy005 A) := by
  unfold nb081AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0004 A) 1)

theorem nb081_alphaDummy_x_ne_007 (x y : Var) : x ≠ (nb081AlphaDummy007 x y) := by
  unfold nb081AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0006 x y) 1)

theorem nb081_alphaDummy_000_ne_004 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy004 A) := by
  unfold nb081AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0004 A) 0)

theorem nb081_alphaDummy_x_ne_006 (x y : Var) : x ≠ (nb081AlphaDummy006 x y) := by
  unfold nb081AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0006 x y) 0)

theorem nb081_alphaDummy_000_ne_010 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy010 A) := by
  unfold nb081AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0008 A) 0)

theorem nb081_alphaDummy_x_ne_011 (x y : Var) : x ≠ (nb081AlphaDummy011 x y) := by
  unfold nb081AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0009 x y) 0)

theorem nb081_alphaDummy_000_ne_008 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy008 A) := by
  unfold nb081AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0005 A) 0)

theorem nb081_alphaDummy_x_ne_009 (x y : Var) : x ≠ (nb081AlphaDummy009 x y) := by
  unfold nb081AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0007 x y) 0)

theorem nb081_alphaDummy_000_ne_046 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy046 A) := by
  unfold nb081AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0048 A) 0)

theorem nb081_alphaDummy_x_ne_047 (x : Var) : x ≠ (nb081AlphaDummy047 x) := by
  unfold nb081AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0049 x) 0)

theorem nb081_alphaDummy_000_ne_044 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy044 A) := by
  unfold nb081AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0046 A) 0)

theorem nb081_alphaDummy_x_ne_045 (x : Var) : x ≠ (nb081AlphaDummy045 x) := by
  unfold nb081AlphaDummy045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0047 x) 0)

theorem nb081_alphaDummy_000_ne_042 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy042 A) := by
  unfold nb081AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0044 A) 0)

theorem nb081_alphaDummy_x_ne_043 (x : Var) : x ≠ (nb081AlphaDummy043 x) := by
  unfold nb081AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0045 x) 0)

theorem nb081_alphaDummy_000_ne_040 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy040 A) := by
  unfold nb081AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0042 A) 0)

theorem nb081_alphaDummy_x_ne_041 (x y : Var) : x ≠ (nb081AlphaDummy041 x y) := by
  unfold nb081AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0043 x y) 0)

theorem nb081_alphaDummy_000_ne_054 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy054 A) := by
  unfold nb081AlphaDummy054
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0056 A) 0)

theorem nb081_alphaDummy_x_ne_055 (x : Var) : x ≠ (nb081AlphaDummy055 x) := by
  unfold nb081AlphaDummy055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0057 x) 0)

theorem nb081_alphaDummy_000_ne_052 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy052 A) := by
  unfold nb081AlphaDummy052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0054 A) 0)

theorem nb081_alphaDummy_x_ne_053 (x y : Var) : x ≠ (nb081AlphaDummy053 x y) := by
  unfold nb081AlphaDummy053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0055 x y) 0)

theorem nb081_alphaDummy_000_ne_050 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy050 A) := by
  unfold nb081AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0052 A) 0)

theorem nb081_alphaDummy_x_ne_051 (x y : Var) : x ≠ (nb081AlphaDummy051 x y) := by
  unfold nb081AlphaDummy051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0053 x y) 0)

theorem nb081_alphaDummy_000_ne_048 (A : Class) :
    (nb081AlphaDummy000 A) ≠ (nb081AlphaDummy048 A) := by
  unfold nb081AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0050 A) 0)

theorem nb081_alphaDummy_x_ne_049 (x y : Var) : x ≠ (nb081AlphaDummy049 x y) := by
  unfold nb081AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0051 x y) 0)

theorem nb081_alphaDummy_001_ne_058 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy058 A) := by
  unfold nb081AlphaDummy058
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0068 A) 0)

theorem nb081_alphaDummy_y_ne_059 (y : Var) : y ≠ (nb081AlphaDummy059 y) := by
  unfold nb081AlphaDummy059
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0069 y) 0)

theorem nb081_alphaDummy_001_ne_056 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy056 A) := by
  unfold nb081AlphaDummy056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0066 A) 0)

theorem nb081_alphaDummy_y_ne_057 (y : Var) : y ≠ (nb081AlphaDummy057 y) := by
  unfold nb081AlphaDummy057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0067 y) 0)

theorem nb081_alphaDummy_001_ne_052 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy052 A) := by
  unfold nb081AlphaDummy052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0064 A) 0)

theorem nb081_alphaDummy_y_ne_053 (x y : Var) : y ≠ (nb081AlphaDummy053 x y) := by
  unfold nb081AlphaDummy053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0065 x y) 0)

theorem nb081_alphaDummy_001_ne_050 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy050 A) := by
  unfold nb081AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0062 A) 0)

theorem nb081_alphaDummy_y_ne_051 (x y : Var) : y ≠ (nb081AlphaDummy051 x y) := by
  unfold nb081AlphaDummy051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0063 x y) 0)

theorem nb081_alphaDummy_001_ne_048 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy048 A) := by
  unfold nb081AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0060 A) 0)

theorem nb081_alphaDummy_y_ne_049 (x y : Var) : y ≠ (nb081AlphaDummy049 x y) := by
  unfold nb081AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0061 x y) 0)

theorem nb081_alphaDummy_001_ne_040 (A : Class) :
    (nb081AlphaDummy001 A) ≠ (nb081AlphaDummy040 A) := by
  unfold nb081AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0058 A) 0)

theorem nb081_alphaDummy_y_ne_041 (x y : Var) : y ≠ (nb081AlphaDummy041 x y) := by
  unfold nb081AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb081_support_mem_0059 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb081_split_alpha_0001`. -/
@[expose]
noncomputable def nb081SplitAlpha0001 (x : Var) (y : Var) (A : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb081AlphaDummy001 A), y), ((nb081AlphaDummy000 A), x),
        ((nb081AlphaDummy002 A), (nb081AlphaDummy003 x y A))]
      (Wff.imp (Wff.classEq (Class.cv (nb081AlphaDummy002 A))
          (synCop (Class.cv (nb081AlphaDummy000 A)) (Class.cv (nb081AlphaDummy001 A))))
        (Wff.neg (Wff.classMem (synCopk (Class.cv (nb081AlphaDummy000 A))
              (Class.cv (nb081AlphaDummy001 A))) A)))
      (Wff.imp (Wff.classEq (Class.cv (nb081AlphaDummy003 x y A))
          (synCop (Class.cv x) (Class.cv y)))
        (Wff.neg (Wff.classMem (synCopk (Class.cv x) (Class.cv y)) A))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb081_alphaDummy_001_ne_002 A))
            (Ne.symm (nb081_alphaDummy_y_ne_003 x y A)) <| TAlphaVar.there
            (Ne.symm (nb081_alphaDummy_000_ne_002 A)) (Ne.symm (nb081_alphaDummy_x_ne_003 x y A)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb081_alphaDummy_000_ne_005 A) (nb081_alphaDummy_x_ne_007 x y) <|
              TAlphaVar.there (nb081_alphaDummy_000_ne_004 A) (nb081_alphaDummy_x_ne_006 x y) <|
              TAlphaVar.there (nb081_alphaDummy_000_ne_010 A) (nb081_alphaDummy_x_ne_011 x y) <|
              TAlphaVar.there (nb081_alphaDummy_000_ne_008 A) (nb081_alphaDummy_x_ne_009 x y) <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb081AlphaDummy000 A))).fv ∪ ((Class.cv
                    (nb081AlphaDummy001 A))).fv) (by decide))
                (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb081_alphaDummy_005_ne_012 A) (nb081_alphaDummy_007_ne_014 x y) <|
              TAlphaVar.there (nb081_alphaDummy_005_ne_013 A) (nb081_alphaDummy_007_ne_015 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb081AlphaDummy005 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb081AlphaDummy007 x y))).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
            (TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb081_alphaDummy_012_ne_019 A)
                        (nb081_alphaDummy_014_ne_022 x y) <| TAlphaVar.there
                        (nb081_alphaDummy_012_ne_018 A) (nb081_alphaDummy_014_ne_021 x y) <|
                      TAlphaVar.there (nb081_alphaDummy_012_ne_016 A)
                        (nb081_alphaDummy_014_ne_017 x y) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
                  TAlphaWff.conj
                    (TAlphaWff.classEq
                        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                              TAlphaClass.cv <| TAlphaVar.there (nb081_alphaDummy_019_ne_026 A)
                                (nb081_alphaDummy_022_ne_027 x y) <| TAlphaVar.there
                                (nb081_alphaDummy_019_ne_024 A) (nb081_alphaDummy_022_ne_025 x y) <|
                              TAlphaVar.there
                                (freshVar_injective (((Class.cv (nb081AlphaDummy012 A))).fv ∪
                                    ((synC1c)).fv) (by decide))
                                (freshVar_injective (((Class.cv (nb081AlphaDummy014 x y))).fv ∪
                                    ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb081_alphaDummy_020_ne_026 A)
                            (nb081_alphaDummy_023_ne_027 x y) <| TAlphaVar.there
                            (nb081_alphaDummy_020_ne_024 A) (nb081_alphaDummy_023_ne_025 x y) <|
                          TAlphaVar.here _ _ _) <|
                      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
                  TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb081AlphaDummy012 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb081AlphaDummy014 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb081AlphaDummy012 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb081AlphaDummy014 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb081_alphaDummy_019_ne_030 A)
                        (nb081_alphaDummy_022_ne_031 x y) <| TAlphaVar.there
                        (nb081_alphaDummy_019_ne_028 A) (nb081_alphaDummy_022_ne_029 x y) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb081AlphaDummy012 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb081AlphaDummy014 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb081_alphaDummy_020_ne_032 A)
                    (nb081_alphaDummy_023_ne_033 x y) <| TAlphaVar.there
                    (nb081_alphaDummy_020_ne_028 A) (nb081_alphaDummy_023_ne_029 x y) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classMem
                (TAlphaClass.cv <| TAlphaVar.there (nb081_alphaDummy_012_ne_016 A)
                    (nb081_alphaDummy_014_ne_017 x y) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb081_alphaDummy_012_ne_016 A) (nb081_alphaDummy_014_ne_017 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb081_alphaDummy_012_ne_016 A) (nb081_alphaDummy_014_ne_017 x y) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb081SplitAlpha0000 x y A))) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_046 A) (nb081_alphaDummy_x_ne_047 x) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_044 A) (nb081_alphaDummy_x_ne_045 x) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_042 A) (nb081_alphaDummy_x_ne_043 x) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_040 A) (nb081_alphaDummy_x_ne_041 x y) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_046 A) (nb081_alphaDummy_x_ne_047 x) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_054 A) (nb081_alphaDummy_x_ne_055 x) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_052 A) (nb081_alphaDummy_x_ne_053 x y) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_050 A) (nb081_alphaDummy_x_ne_051 x y) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_048 A) (nb081_alphaDummy_x_ne_049 x y) <|
          TAlphaVar.there (nb081_alphaDummy_000_ne_040 A) (nb081_alphaDummy_x_ne_041 x y) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb081_alphaDummy_001_ne_058 A) (nb081_alphaDummy_y_ne_059 y) <|
      TAlphaVar.there (nb081_alphaDummy_001_ne_056 A) (nb081_alphaDummy_y_ne_057 y) <|
      TAlphaVar.there (nb081_alphaDummy_001_ne_052 A) (nb081_alphaDummy_y_ne_053 x y) <|
      TAlphaVar.there (nb081_alphaDummy_001_ne_050 A) (nb081_alphaDummy_y_ne_051 x y) <|
      TAlphaVar.there (nb081_alphaDummy_001_ne_048 A) (nb081_alphaDummy_y_ne_049 x y) <|
      TAlphaVar.there (nb081_alphaDummy_001_ne_040 A) (nb081_alphaDummy_y_ne_041 x y) <|
      TAlphaVar.here _ _ _) <|
  TAlphaClass.reflOfReflOn
    ([((nb081AlphaDummy001 A), y), ((nb081AlphaDummy000 A), x), ((nb081AlphaDummy002 A),
        (nb081AlphaDummy003 x y A))])
    A (nb081FocusedRefl0000 x y A dv_A_x dv_A_y)

/-- Checked nominal proof certificate identified upstream as `nominal_df_kqrel`. -/
@[expose]
noncomputable def nominalDfKqrel (x : Var) (y : Var) (A : Class) (dv_A_x : x ∉ A.fv)
    (dv_A_y : y ∉ A.fv) (dv_x_y : x ≠ y) :
    Nominal.NPrf
      (.classEq (synCkqrel A) (synCopab x y (.classMem (synCopk (.cv x) (.cv y)) A))) :=
  by
  exact
    Nominal.alphaClassEq
      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.ex
            (TAlphaWff.neg (nb081SplitAlpha0001 x y A dv_A_x dv_A_y dv_x_y)))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
