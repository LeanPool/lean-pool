/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4C079C001Part004

/-! NF weak partition development: NAR4C079C001Part005. -/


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

theorem nb079_alphaDummy_000_ne_009 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy009 A) := by
  unfold nb079AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0006 A) 0)

theorem nb079_alphaDummy_x_ne_010 (x : Var) : x ≠ (nb079AlphaDummy010 x) := by
  unfold nb079AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0007 x) 0)

theorem nb079_alphaDummy_000_ne_007 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy007 A) := by
  unfold nb079AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0004 A) 0)

theorem nb079_alphaDummy_x_ne_008 (x : Var) : x ≠ (nb079AlphaDummy008 x) := by
  unfold nb079AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0005 x) 0)

theorem nb079_alphaDummy_000_ne_005 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy005 A) := by
  unfold nb079AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0002 A) 0)

theorem nb079_alphaDummy_x_ne_006 (x : Var) : x ≠ (nb079AlphaDummy006 x) := by
  unfold nb079AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0003 x) 0)

theorem nb079_alphaDummy_000_ne_003 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy003 A) := by
  unfold nb079AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0000 A) 0)

theorem nb079_alphaDummy_x_ne_004 (x y : Var) : x ≠ (nb079AlphaDummy004 x y) := by
  unfold nb079AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0001 x y) 0)

theorem nb079_alphaDummy_000_ne_017 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy017 A) := by
  unfold nb079AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0014 A) 0)

theorem nb079_alphaDummy_x_ne_018 (x : Var) : x ≠ (nb079AlphaDummy018 x) := by
  unfold nb079AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0015 x) 0)

theorem nb079_alphaDummy_000_ne_015 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy015 A) := by
  unfold nb079AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0012 A) 0)

theorem nb079_alphaDummy_x_ne_016 (x y : Var) : x ≠ (nb079AlphaDummy016 x y) := by
  unfold nb079AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0013 x y) 0)

theorem nb079_alphaDummy_000_ne_013 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy013 A) := by
  unfold nb079AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0010 A) 0)

theorem nb079_alphaDummy_x_ne_014 (x y : Var) : x ≠ (nb079AlphaDummy014 x y) := by
  unfold nb079AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0011 x y) 0)

theorem nb079_alphaDummy_000_ne_011 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy011 A) := by
  unfold nb079AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0008 A) 0)

theorem nb079_alphaDummy_x_ne_012 (x y : Var) : x ≠ (nb079AlphaDummy012 x y) := by
  unfold nb079AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0009 x y) 0)

theorem nb079_alphaDummy_001_ne_021 (A : Class) :
    (nb079AlphaDummy001 A) ≠ (nb079AlphaDummy021 A) := by
  unfold nb079AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0026 A) 0)

theorem nb079_alphaDummy_y_ne_022 (y : Var) : y ≠ (nb079AlphaDummy022 y) := by
  unfold nb079AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0027 y) 0)

theorem nb079_alphaDummy_001_ne_019 (A : Class) :
    (nb079AlphaDummy001 A) ≠ (nb079AlphaDummy019 A) := by
  unfold nb079AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0024 A) 0)

theorem nb079_alphaDummy_y_ne_020 (y : Var) : y ≠ (nb079AlphaDummy020 y) := by
  unfold nb079AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0025 y) 0)

theorem nb079_alphaDummy_001_ne_015 (A : Class) :
    (nb079AlphaDummy001 A) ≠ (nb079AlphaDummy015 A) := by
  unfold nb079AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0022 A) 0)

theorem nb079_alphaDummy_y_ne_016 (x y : Var) : y ≠ (nb079AlphaDummy016 x y) := by
  unfold nb079AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0023 x y) 0)

theorem nb079_alphaDummy_001_ne_013 (A : Class) :
    (nb079AlphaDummy001 A) ≠ (nb079AlphaDummy013 A) := by
  unfold nb079AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0020 A) 0)

theorem nb079_alphaDummy_y_ne_014 (x y : Var) : y ≠ (nb079AlphaDummy014 x y) := by
  unfold nb079AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0021 x y) 0)

theorem nb079_alphaDummy_001_ne_011 (A : Class) :
    (nb079AlphaDummy001 A) ≠ (nb079AlphaDummy011 A) := by
  unfold nb079AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0018 A) 0)

theorem nb079_alphaDummy_y_ne_012 (x y : Var) : y ≠ (nb079AlphaDummy012 x y) := by
  unfold nb079AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0019 x y) 0)

theorem nb079_alphaDummy_001_ne_003 (A : Class) :
    (nb079AlphaDummy001 A) ≠ (nb079AlphaDummy003 A) := by
  unfold nb079AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0016 A) 0)

theorem nb079_alphaDummy_y_ne_004 (x y : Var) : y ≠ (nb079AlphaDummy004 x y) := by
  unfold nb079AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0017 x y) 0)

theorem nb079_alphaDummy_000_ne_024 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy024 A) := by
  unfold nb079AlphaDummy024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0028 A) 1)

theorem nb079_alphaDummy_x_ne_026 (x y : Var) : x ≠ (nb079AlphaDummy026 x y) := by
  unfold nb079AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0030 x y) 1)

theorem nb079_alphaDummy_000_ne_023 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy023 A) := by
  unfold nb079AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0028 A) 0)

theorem nb079_alphaDummy_x_ne_025 (x y : Var) : x ≠ (nb079AlphaDummy025 x y) := by
  unfold nb079AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0030 x y) 0)

theorem nb079_alphaDummy_000_ne_029 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy029 A) := by
  unfold nb079AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0032 A) 0)

theorem nb079_alphaDummy_x_ne_030 (x y : Var) : x ≠ (nb079AlphaDummy030 x y) := by
  unfold nb079AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0033 x y) 0)

theorem nb079_alphaDummy_000_ne_027 (A : Class) :
    (nb079AlphaDummy000 A) ≠ (nb079AlphaDummy027 A) := by
  unfold nb079AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0029 A) 0)

theorem nb079_alphaDummy_x_ne_028 (x y : Var) : x ≠ (nb079AlphaDummy028 x y) := by
  unfold nb079AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb079_support_mem_0031 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb079_split_alpha_0001`. -/
@[expose]
noncomputable def nb079SplitAlpha0001 (x : Var) (y : Var) (z : Var) (A : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_x_y : x ≠ y)
    (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    TAlphaWff
      [((nb079AlphaDummy001 A), y), ((nb079AlphaDummy000 A), x),
        ((nb079AlphaDummy002 A), z)]
      (Wff.imp (Wff.classEq (Class.cv (nb079AlphaDummy002 A))
          (synCopk (Class.cv (nb079AlphaDummy000 A)) (Class.cv (nb079AlphaDummy001 A))))
        (Wff.neg (Wff.classMem (synCop (Class.cv (nb079AlphaDummy000 A))
              (Class.cv (nb079AlphaDummy001 A))) A)))
      (Wff.imp (Wff.classEq (Class.cv z) (synCopk (Class.cv x) (Class.cv y)))
        (Wff.neg (Wff.classMem (synCop (Class.cv x) (Class.cv y)) A))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_y_z) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_x_z) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_009 A) (nb079_alphaDummy_x_ne_010 x) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_007 A) (nb079_alphaDummy_x_ne_008 x) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_005 A) (nb079_alphaDummy_x_ne_006 x) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_003 A) (nb079_alphaDummy_x_ne_004 x y) <|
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
          TAlphaVar.there (nb079_alphaDummy_000_ne_009 A) (nb079_alphaDummy_x_ne_010 x) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_017 A) (nb079_alphaDummy_x_ne_018 x) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_015 A) (nb079_alphaDummy_x_ne_016 x y) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_013 A) (nb079_alphaDummy_x_ne_014 x y) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_011 A) (nb079_alphaDummy_x_ne_012 x y) <|
          TAlphaVar.there (nb079_alphaDummy_000_ne_003 A) (nb079_alphaDummy_x_ne_004 x y) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb079_alphaDummy_001_ne_021 A) (nb079_alphaDummy_y_ne_022 y) <|
      TAlphaVar.there (nb079_alphaDummy_001_ne_019 A) (nb079_alphaDummy_y_ne_020 y) <|
      TAlphaVar.there (nb079_alphaDummy_001_ne_015 A) (nb079_alphaDummy_y_ne_016 x y) <|
      TAlphaVar.there (nb079_alphaDummy_001_ne_013 A) (nb079_alphaDummy_y_ne_014 x y) <|
      TAlphaVar.there (nb079_alphaDummy_001_ne_011 A) (nb079_alphaDummy_y_ne_012 x y) <|
      TAlphaVar.there (nb079_alphaDummy_001_ne_003 A) (nb079_alphaDummy_y_ne_004 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb079_alphaDummy_000_ne_024 A) (nb079_alphaDummy_x_ne_026 x y) <|
              TAlphaVar.there (nb079_alphaDummy_000_ne_023 A) (nb079_alphaDummy_x_ne_025 x y) <|
              TAlphaVar.there (nb079_alphaDummy_000_ne_029 A) (nb079_alphaDummy_x_ne_030 x y) <|
              TAlphaVar.there (nb079_alphaDummy_000_ne_027 A) (nb079_alphaDummy_x_ne_028 x y) <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb079AlphaDummy000 A))).fv ∪ ((Class.cv
                    (nb079AlphaDummy001 A))).fv) (by decide))
                (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb079_alphaDummy_024_ne_031 A) (nb079_alphaDummy_026_ne_033 x y) <|
              TAlphaVar.there (nb079_alphaDummy_024_ne_032 A) (nb079_alphaDummy_026_ne_034 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb079AlphaDummy024 A))).fv) (by decide))
                (freshVar_injective (((Class.cv (nb079AlphaDummy026 x y))).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
            (TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there (nb079_alphaDummy_031_ne_038 A)
                        (nb079_alphaDummy_033_ne_041 x y) <| TAlphaVar.there
                        (nb079_alphaDummy_031_ne_037 A) (nb079_alphaDummy_033_ne_040 x y) <|
                      TAlphaVar.there (nb079_alphaDummy_031_ne_035 A)
                        (nb079_alphaDummy_033_ne_036 x y) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.ex <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
                  TAlphaWff.conj
                    (TAlphaWff.classEq
                        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                              TAlphaClass.cv <| TAlphaVar.there (nb079_alphaDummy_038_ne_045 A)
                                (nb079_alphaDummy_041_ne_046 x y) <| TAlphaVar.there
                                (nb079_alphaDummy_038_ne_043 A) (nb079_alphaDummy_041_ne_044 x y) <|
                              TAlphaVar.there
                                (freshVar_injective (((Class.cv (nb079AlphaDummy031 A))).fv ∪
                                    ((synC1c)).fv) (by decide))
                                (freshVar_injective (((Class.cv (nb079AlphaDummy033 x y))).fv ∪
                                    ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb079_alphaDummy_039_ne_045 A)
                            (nb079_alphaDummy_042_ne_046 x y) <| TAlphaVar.there
                            (nb079_alphaDummy_039_ne_043 A) (nb079_alphaDummy_042_ne_044 x y) <|
                          TAlphaVar.here _ _ _) <|
                      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
                  TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb079AlphaDummy031 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb079AlphaDummy033 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb079AlphaDummy031 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb079AlphaDummy033 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb079_alphaDummy_038_ne_049 A)
                        (nb079_alphaDummy_041_ne_050 x y) <| TAlphaVar.there
                        (nb079_alphaDummy_038_ne_047 A) (nb079_alphaDummy_041_ne_048 x y) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb079AlphaDummy031 A))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb079AlphaDummy033 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb079_alphaDummy_039_ne_051 A)
                    (nb079_alphaDummy_042_ne_052 x y) <| TAlphaVar.there
                    (nb079_alphaDummy_039_ne_047 A) (nb079_alphaDummy_042_ne_048 x y) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.classMem
                (TAlphaClass.cv <| TAlphaVar.there (nb079_alphaDummy_031_ne_035 A)
                    (nb079_alphaDummy_033_ne_036 x y) <| TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb079_alphaDummy_031_ne_035 A) (nb079_alphaDummy_033_ne_036 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb079_alphaDummy_031_ne_035 A) (nb079_alphaDummy_033_ne_036 x y) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (nb079SplitAlpha0000 x y z A))) <|
  TAlphaClass.reflOfReflOn
    [((nb079AlphaDummy001 A), y), ((nb079AlphaDummy000 A), x), ((nb079AlphaDummy002 A), z)] A
    (nb079FocusedRefl0000 x y z A dv_A_x dv_A_y dv_A_z)

/-- Checked nominal proof certificate identified upstream as `nominal_df_qkrel`. -/
@[expose]
noncomputable def nominalDfQkrel (x : Var) (y : Var) (z : Var) (A : Class)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_x_y : x ≠ y)
    (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.classEq (synCqkrel A) (.cab z (synWex x (synWex y
              (synWa (.classEq (.cv z) (synCopk (.cv x) (.cv y)))
                (.classMem (synCop (.cv x) (.cv y)) A)))))) :=
  by
  exact
    Nominal.alphaClassEq
      (TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg
              (nb079SplitAlpha0001 x y z A dv_A_x dv_A_y dv_A_z dv_x_y dv_x_z dv_y_z)))))

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
