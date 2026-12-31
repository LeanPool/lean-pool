/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C094M3Part001

/-! NF weak partition development: NAR4H5C094M3Part002. -/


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

theorem nb094_alphaDummy_000_ne_015 : nb094AlphaDummy000 ≠ nb094AlphaDummy015 := by
  unfold nb094AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0014 1)

theorem nb094_alphaDummy_x_ne_017 (x y : Var) : x ≠ (nb094AlphaDummy017 x y) := by
  unfold nb094AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0016 x y) 1)

theorem nb094_alphaDummy_000_ne_014 : nb094AlphaDummy000 ≠ nb094AlphaDummy014 := by
  unfold nb094AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0014 0)

theorem nb094_alphaDummy_x_ne_016 (x y : Var) : x ≠ (nb094AlphaDummy016 x y) := by
  unfold nb094AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0016 x y) 0)

theorem nb094_alphaDummy_000_ne_020 : nb094AlphaDummy000 ≠ nb094AlphaDummy020 := by
  unfold nb094AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0018 0)

theorem nb094_alphaDummy_x_ne_021 (x y : Var) : x ≠ (nb094AlphaDummy021 x y) := by
  unfold nb094AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0019 x y) 0)

theorem nb094_alphaDummy_000_ne_018 : nb094AlphaDummy000 ≠ nb094AlphaDummy018 := by
  unfold nb094AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0015 0)

theorem nb094_alphaDummy_x_ne_019 (x y : Var) : x ≠ (nb094AlphaDummy019 x y) := by
  unfold nb094AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0017 x y) 0)

theorem nb094_alphaDummy_000_ne_007 : nb094AlphaDummy000 ≠ nb094AlphaDummy007 := by
  unfold nb094AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0008 1)

theorem nb094_alphaDummy_x_ne_009 (x y : Var) : x ≠ (nb094AlphaDummy009 x y) := by
  unfold nb094AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0010 x y) 1)

theorem nb094_alphaDummy_000_ne_006 : nb094AlphaDummy000 ≠ nb094AlphaDummy006 := by
  unfold nb094AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0008 0)

theorem nb094_alphaDummy_x_ne_008 (x y : Var) : x ≠ (nb094AlphaDummy008 x y) := by
  unfold nb094AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0010 x y) 0)

theorem nb094_alphaDummy_000_ne_012 : nb094AlphaDummy000 ≠ nb094AlphaDummy012 := by
  unfold nb094AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0012 0)

theorem nb094_alphaDummy_x_ne_013 (x y : Var) : x ≠ (nb094AlphaDummy013 x y) := by
  unfold nb094AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0013 x y) 0)

theorem nb094_alphaDummy_000_ne_010 : nb094AlphaDummy000 ≠ nb094AlphaDummy010 := by
  unfold nb094AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0009 0)

theorem nb094_alphaDummy_x_ne_011 (x y : Var) : x ≠ (nb094AlphaDummy011 x y) := by
  unfold nb094AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0011 x y) 0)

theorem nb094_alphaDummy_000_ne_002 : nb094AlphaDummy000 ≠ nb094AlphaDummy002 := by
  unfold nb094AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0006 0)

theorem nb094_alphaDummy_x_ne_003 (x y : Var) : x ≠ (nb094AlphaDummy003 x y) := by
  unfold nb094AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0007 x y) 0)

theorem nb094_alphaDummy_015_ne_022 : nb094AlphaDummy015 ≠ nb094AlphaDummy022 := by
  unfold nb094AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0020 0)

theorem nb094_alphaDummy_017_ne_024 (x y : Var) :
    (nb094AlphaDummy017 x y) ≠ (nb094AlphaDummy024 x y) := by
  unfold nb094AlphaDummy024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0021 x y) 0)

theorem nb094_alphaDummy_015_ne_023 : nb094AlphaDummy015 ≠ nb094AlphaDummy023 := by
  unfold nb094AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0020 1)

theorem nb094_alphaDummy_017_ne_025 (x y : Var) :
    (nb094AlphaDummy017 x y) ≠ (nb094AlphaDummy025 x y) := by
  unfold nb094AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0021 x y) 1)

theorem nb094_alphaDummy_022_ne_029 : nb094AlphaDummy022 ≠ nb094AlphaDummy029 := by
  unfold nb094AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0024 1)

theorem nb094_alphaDummy_024_ne_032 (x y : Var) :
    (nb094AlphaDummy024 x y) ≠ (nb094AlphaDummy032 x y) := by
  unfold nb094AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0025 x y) 1)

theorem nb094_alphaDummy_022_ne_028 : nb094AlphaDummy022 ≠ nb094AlphaDummy028 := by
  unfold nb094AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0024 0)

theorem nb094_alphaDummy_024_ne_031 (x y : Var) :
    (nb094AlphaDummy024 x y) ≠ (nb094AlphaDummy031 x y) := by
  unfold nb094AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0025 x y) 0)

theorem nb094_alphaDummy_022_ne_026 : nb094AlphaDummy022 ≠ nb094AlphaDummy026 := by
  unfold nb094AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0022 0)

theorem nb094_alphaDummy_024_ne_027 (x y : Var) :
    (nb094AlphaDummy024 x y) ≠ (nb094AlphaDummy027 x y) := by
  unfold nb094AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0023 x y) 0)

theorem nb094_alphaDummy_029_ne_036 : nb094AlphaDummy029 ≠ nb094AlphaDummy036 := by
  unfold nb094AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0028 0)

theorem nb094_alphaDummy_032_ne_037 (x y : Var) :
    (nb094AlphaDummy032 x y) ≠ (nb094AlphaDummy037 x y) := by
  unfold nb094AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0029 x y) 0)

theorem nb094_alphaDummy_029_ne_034 : nb094AlphaDummy029 ≠ nb094AlphaDummy034 := by
  unfold nb094AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0026 0)

theorem nb094_alphaDummy_032_ne_035 (x y : Var) :
    (nb094AlphaDummy032 x y) ≠ (nb094AlphaDummy035 x y) := by
  unfold nb094AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0027 x y) 0)

theorem nb094_alphaDummy_030_ne_036 : nb094AlphaDummy030 ≠ nb094AlphaDummy036 := by
  unfold nb094AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0032 0)

theorem nb094_alphaDummy_033_ne_037 (x y : Var) :
    (nb094AlphaDummy033 x y) ≠ (nb094AlphaDummy037 x y) := by
  unfold nb094AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0033 x y) 0)

theorem nb094_alphaDummy_030_ne_034 : nb094AlphaDummy030 ≠ nb094AlphaDummy034 := by
  unfold nb094AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0030 0)

theorem nb094_alphaDummy_033_ne_035 (x y : Var) :
    (nb094AlphaDummy033 x y) ≠ (nb094AlphaDummy035 x y) := by
  unfold nb094AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0031 x y) 0)

theorem nb094_alphaDummy_029_ne_040 : nb094AlphaDummy029 ≠ nb094AlphaDummy040 := by
  unfold nb094AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0036 0)

theorem nb094_alphaDummy_032_ne_041 (x y : Var) :
    (nb094AlphaDummy032 x y) ≠ (nb094AlphaDummy041 x y) := by
  unfold nb094AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0037 x y) 0)

theorem nb094_alphaDummy_029_ne_038 : nb094AlphaDummy029 ≠ nb094AlphaDummy038 := by
  unfold nb094AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0034 0)

theorem nb094_alphaDummy_032_ne_039 (x y : Var) :
    (nb094AlphaDummy032 x y) ≠ (nb094AlphaDummy039 x y) := by
  unfold nb094AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0035 x y) 0)

theorem nb094_alphaDummy_030_ne_042 : nb094AlphaDummy030 ≠ nb094AlphaDummy042 := by
  unfold nb094AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0040 0)

theorem nb094_alphaDummy_033_ne_043 (x y : Var) :
    (nb094AlphaDummy033 x y) ≠ (nb094AlphaDummy043 x y) := by
  unfold nb094AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0041 x y) 0)

theorem nb094_alphaDummy_030_ne_038 : nb094AlphaDummy030 ≠ nb094AlphaDummy038 := by
  unfold nb094AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0038 0)

theorem nb094_alphaDummy_033_ne_039 (x y : Var) :
    (nb094AlphaDummy033 x y) ≠ (nb094AlphaDummy039 x y) := by
  unfold nb094AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0039 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb094_split_alpha_0000`. -/
@[expose]
noncomputable def nb094SplitAlpha0000 (x : Var) (y : Var) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb094AlphaDummy020), (nb094AlphaDummy021 x y)),
        ((nb094AlphaDummy018), (nb094AlphaDummy019 x y)),
        ((nb094AlphaDummy007), (nb094AlphaDummy009 x y)),
        ((nb094AlphaDummy006), (nb094AlphaDummy008 x y)),
        ((nb094AlphaDummy012), (nb094AlphaDummy013 x y)),
        ((nb094AlphaDummy010), (nb094AlphaDummy011 x y)),
        ((nb094AlphaDummy002), (nb094AlphaDummy003 x y)),
        ((nb094AlphaDummy001), y), ((nb094AlphaDummy000), x),
        ((nb094AlphaDummy004), (nb094AlphaDummy005 x y))]
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy020))
          (Class.cab (nb094AlphaDummy014)
            (synWrex (nb094AlphaDummy015) (Class.cv (nb094AlphaDummy000))
              (Wff.classEq (Class.cv (nb094AlphaDummy014))
                (synCphi (Class.cv (nb094AlphaDummy015))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb094AlphaDummy020)) (Class.cab (nb094AlphaDummy014)
              (synWrex (nb094AlphaDummy015) (Class.cv (nb094AlphaDummy000))
                (Wff.classEq (Class.cv (nb094AlphaDummy014))
                  (synCphi (Class.cv (nb094AlphaDummy015)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy021 x y))
          (Class.cab (nb094AlphaDummy016 x y)
            (synWrex (nb094AlphaDummy017 x y) (Class.cv x)
              (Wff.classEq (Class.cv (nb094AlphaDummy016 x y))
                (synCphi (Class.cv (nb094AlphaDummy017 x y))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb094AlphaDummy021 x y))
            (Class.cab (nb094AlphaDummy016 x y)
              (synWrex (nb094AlphaDummy017 x y) (Class.cv x)
                (Wff.classEq (Class.cv (nb094AlphaDummy016 x y))
                  (synCphi (Class.cv (nb094AlphaDummy017 x y))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_000_ne_015 (nb094_alphaDummy_x_ne_017 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_014 (nb094_alphaDummy_x_ne_016 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_020 (nb094_alphaDummy_x_ne_021 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_018 (nb094_alphaDummy_x_ne_019 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_007 (nb094_alphaDummy_x_ne_009 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_006 (nb094_alphaDummy_x_ne_008 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_012 (nb094_alphaDummy_x_ne_013 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_010 (nb094_alphaDummy_x_ne_011 x y) <|
      TAlphaVar.there nb094_alphaDummy_000_ne_002 (nb094_alphaDummy_x_ne_003 x y) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb094AlphaDummy000))).fv ∪ ((Class.cv
            (nb094AlphaDummy001))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_015_ne_022 (nb094_alphaDummy_017_ne_024 x y) <|
      TAlphaVar.there nb094_alphaDummy_015_ne_023 (nb094_alphaDummy_017_ne_025 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb094AlphaDummy015))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb094AlphaDummy017 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_022_ne_029 (nb094_alphaDummy_024_ne_032 x y) <|
              TAlphaVar.there nb094_alphaDummy_022_ne_028 (nb094_alphaDummy_024_ne_031 x y) <|
              TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb094_alphaDummy_029_ne_036
                        (nb094_alphaDummy_032_ne_037 x y) <| TAlphaVar.there
                        nb094_alphaDummy_029_ne_034 (nb094_alphaDummy_032_ne_035 x y) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb094_alphaDummy_030_ne_036 (nb094_alphaDummy_033_ne_037 x y) <|
                  TAlphaVar.there nb094_alphaDummy_030_ne_034 (nb094_alphaDummy_033_ne_035 x y) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_029_ne_040 (nb094_alphaDummy_032_ne_041 x y) <|
              TAlphaVar.there nb094_alphaDummy_029_ne_038 (nb094_alphaDummy_032_ne_039 x y) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_030_ne_042 (nb094_alphaDummy_033_ne_043 x y) <|
          TAlphaVar.there nb094_alphaDummy_030_ne_038 (nb094_alphaDummy_033_ne_039 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])

theorem nb094_alphaDummy_015_ne_048 : nb094AlphaDummy015 ≠ nb094AlphaDummy048 := by
  unfold nb094AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0058 0)

theorem nb094_alphaDummy_017_ne_049 (x y : Var) :
    (nb094AlphaDummy017 x y) ≠ (nb094AlphaDummy049 x y) := by
  unfold nb094AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0059 x y) 0)

theorem nb094_alphaDummy_015_ne_046 : nb094AlphaDummy015 ≠ nb094AlphaDummy046 := by
  unfold nb094AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0056 0)

theorem nb094_alphaDummy_017_ne_047 (x y : Var) :
    (nb094AlphaDummy017 x y) ≠ (nb094AlphaDummy047 x y) := by
  unfold nb094AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0057 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb094_split_alpha_0001`. -/
@[expose]
noncomputable def nb094SplitAlpha0001 (x : Var) (y : Var) :
    TAlphaWff
      [((nb094AlphaDummy046), (nb094AlphaDummy047 x y)),
        ((nb094AlphaDummy015), (nb094AlphaDummy017 x y)),
        ((nb094AlphaDummy014), (nb094AlphaDummy016 x y)),
        ((nb094AlphaDummy044), (nb094AlphaDummy045 x y)),
        ((nb094AlphaDummy018), (nb094AlphaDummy019 x y)),
        ((nb094AlphaDummy007), (nb094AlphaDummy009 x y)),
        ((nb094AlphaDummy006), (nb094AlphaDummy008 x y)),
        ((nb094AlphaDummy012), (nb094AlphaDummy013 x y)),
        ((nb094AlphaDummy010), (nb094AlphaDummy011 x y)),
        ((nb094AlphaDummy002), (nb094AlphaDummy003 x y)),
        ((nb094AlphaDummy001), y), ((nb094AlphaDummy000), x),
        ((nb094AlphaDummy004), (nb094AlphaDummy005 x y))]
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy046))
          (synCcompl (synCphi (Class.cv (nb094AlphaDummy015))))) (Wff.neg
          (Wff.classMem (Class.cv (nb094AlphaDummy046)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy047 x y))
          (synCcompl (synCphi (Class.cv (nb094AlphaDummy017 x y))))) (Wff.neg
          (Wff.classMem (Class.cv (nb094AlphaDummy047 x y))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_015_ne_022 (nb094_alphaDummy_017_ne_024 x y) <|
          TAlphaVar.there nb094_alphaDummy_015_ne_023 (nb094_alphaDummy_017_ne_025 x y) <|
          TAlphaVar.there nb094_alphaDummy_015_ne_048 (nb094_alphaDummy_017_ne_049 x y) <|
          TAlphaVar.there nb094_alphaDummy_015_ne_046 (nb094_alphaDummy_017_ne_047 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb094AlphaDummy015))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb094AlphaDummy017 x y))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb094_alphaDummy_022_ne_029 (nb094_alphaDummy_024_ne_032 x y) <|
                  TAlphaVar.there nb094_alphaDummy_022_ne_028 (nb094_alphaDummy_024_ne_031 x y) <|
                  TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb094_alphaDummy_029_ne_036
                            (nb094_alphaDummy_032_ne_037 x y) <| TAlphaVar.there
                            nb094_alphaDummy_029_ne_034 (nb094_alphaDummy_032_ne_035 x y) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb094_alphaDummy_030_ne_036
                        (nb094_alphaDummy_033_ne_037 x y) <| TAlphaVar.there
                        nb094_alphaDummy_030_ne_034 (nb094_alphaDummy_033_ne_035 x y) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb094_alphaDummy_029_ne_040 (nb094_alphaDummy_032_ne_041 x y) <|
                  TAlphaVar.there nb094_alphaDummy_029_ne_038 (nb094_alphaDummy_032_ne_039 x y) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb094AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb094AlphaDummy024 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_030_ne_042 (nb094_alphaDummy_033_ne_043 x y) <|
              TAlphaVar.there nb094_alphaDummy_030_ne_038 (nb094_alphaDummy_033_ne_039 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_022_ne_026 (nb094_alphaDummy_024_ne_027 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb094_alphaDummy_001_ne_015 : nb094AlphaDummy001 ≠ nb094AlphaDummy015 := by
  unfold nb094AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0050 1)

theorem nb094_alphaDummy_y_ne_017 (x y : Var) : y ≠ (nb094AlphaDummy017 x y) := by
  unfold nb094AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0052 x y) 1)

theorem nb094_alphaDummy_001_ne_014 : nb094AlphaDummy001 ≠ nb094AlphaDummy014 := by
  unfold nb094AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0050 0)

theorem nb094_alphaDummy_y_ne_016 (x y : Var) : y ≠ (nb094AlphaDummy016 x y) := by
  unfold nb094AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0052 x y) 0)

theorem nb094_alphaDummy_001_ne_044 : nb094AlphaDummy001 ≠ nb094AlphaDummy044 := by
  unfold nb094AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0054 0)

theorem nb094_alphaDummy_y_ne_045 (x y : Var) : y ≠ (nb094AlphaDummy045 x y) := by
  unfold nb094AlphaDummy045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0055 x y) 0)

theorem nb094_alphaDummy_001_ne_018 : nb094AlphaDummy001 ≠ nb094AlphaDummy018 := by
  unfold nb094AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0051 0)

theorem nb094_alphaDummy_y_ne_019 (x y : Var) : y ≠ (nb094AlphaDummy019 x y) := by
  unfold nb094AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0053 x y) 0)

theorem nb094_alphaDummy_001_ne_007 : nb094AlphaDummy001 ≠ nb094AlphaDummy007 := by
  unfold nb094AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0044 1)

theorem nb094_alphaDummy_y_ne_009 (x y : Var) : y ≠ (nb094AlphaDummy009 x y) := by
  unfold nb094AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0046 x y) 1)

theorem nb094_alphaDummy_001_ne_006 : nb094AlphaDummy001 ≠ nb094AlphaDummy006 := by
  unfold nb094AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0044 0)

theorem nb094_alphaDummy_y_ne_008 (x y : Var) : y ≠ (nb094AlphaDummy008 x y) := by
  unfold nb094AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0046 x y) 0)

theorem nb094_alphaDummy_001_ne_012 : nb094AlphaDummy001 ≠ nb094AlphaDummy012 := by
  unfold nb094AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0048 0)

theorem nb094_alphaDummy_y_ne_013 (x y : Var) : y ≠ (nb094AlphaDummy013 x y) := by
  unfold nb094AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0049 x y) 0)

theorem nb094_alphaDummy_001_ne_010 : nb094AlphaDummy001 ≠ nb094AlphaDummy010 := by
  unfold nb094AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0045 0)

theorem nb094_alphaDummy_y_ne_011 (x y : Var) : y ≠ (nb094AlphaDummy011 x y) := by
  unfold nb094AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0047 x y) 0)

theorem nb094_alphaDummy_001_ne_002 : nb094AlphaDummy001 ≠ nb094AlphaDummy002 := by
  unfold nb094AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0042 0)

theorem nb094_alphaDummy_y_ne_003 (x y : Var) : y ≠ (nb094AlphaDummy003 x y) := by
  unfold nb094AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0043 x y) 0)

theorem nb094_alphaDummy_007_ne_050 : nb094AlphaDummy007 ≠ nb094AlphaDummy050 := by
  unfold nb094AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0060 0)

theorem nb094_alphaDummy_009_ne_052 (x y : Var) :
    (nb094AlphaDummy009 x y) ≠ (nb094AlphaDummy052 x y) := by
  unfold nb094AlphaDummy052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0061 x y) 0)

theorem nb094_alphaDummy_007_ne_051 : nb094AlphaDummy007 ≠ nb094AlphaDummy051 := by
  unfold nb094AlphaDummy051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0060 1)

theorem nb094_alphaDummy_009_ne_053 (x y : Var) :
    (nb094AlphaDummy009 x y) ≠ (nb094AlphaDummy053 x y) := by
  unfold nb094AlphaDummy053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0061 x y) 1)

theorem nb094_alphaDummy_050_ne_057 : nb094AlphaDummy050 ≠ nb094AlphaDummy057 := by
  unfold nb094AlphaDummy057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0064 1)

theorem nb094_alphaDummy_052_ne_060 (x y : Var) :
    (nb094AlphaDummy052 x y) ≠ (nb094AlphaDummy060 x y) := by
  unfold nb094AlphaDummy060
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0065 x y) 1)

theorem nb094_alphaDummy_050_ne_056 : nb094AlphaDummy050 ≠ nb094AlphaDummy056 := by
  unfold nb094AlphaDummy056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0064 0)

theorem nb094_alphaDummy_052_ne_059 (x y : Var) :
    (nb094AlphaDummy052 x y) ≠ (nb094AlphaDummy059 x y) := by
  unfold nb094AlphaDummy059
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0065 x y) 0)

theorem nb094_alphaDummy_050_ne_054 : nb094AlphaDummy050 ≠ nb094AlphaDummy054 := by
  unfold nb094AlphaDummy054
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0062 0)

theorem nb094_alphaDummy_052_ne_055 (x y : Var) :
    (nb094AlphaDummy052 x y) ≠ (nb094AlphaDummy055 x y) := by
  unfold nb094AlphaDummy055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0063 x y) 0)

theorem nb094_alphaDummy_057_ne_064 : nb094AlphaDummy057 ≠ nb094AlphaDummy064 := by
  unfold nb094AlphaDummy064
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0068 0)

theorem nb094_alphaDummy_060_ne_065 (x y : Var) :
    (nb094AlphaDummy060 x y) ≠ (nb094AlphaDummy065 x y) := by
  unfold nb094AlphaDummy065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0069 x y) 0)

theorem nb094_alphaDummy_057_ne_062 : nb094AlphaDummy057 ≠ nb094AlphaDummy062 := by
  unfold nb094AlphaDummy062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0066 0)

theorem nb094_alphaDummy_060_ne_063 (x y : Var) :
    (nb094AlphaDummy060 x y) ≠ (nb094AlphaDummy063 x y) := by
  unfold nb094AlphaDummy063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0067 x y) 0)

theorem nb094_alphaDummy_058_ne_064 : nb094AlphaDummy058 ≠ nb094AlphaDummy064 := by
  unfold nb094AlphaDummy064
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0072 0)

theorem nb094_alphaDummy_061_ne_065 (x y : Var) :
    (nb094AlphaDummy061 x y) ≠ (nb094AlphaDummy065 x y) := by
  unfold nb094AlphaDummy065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0073 x y) 0)

theorem nb094_alphaDummy_058_ne_062 : nb094AlphaDummy058 ≠ nb094AlphaDummy062 := by
  unfold nb094AlphaDummy062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0070 0)

theorem nb094_alphaDummy_061_ne_063 (x y : Var) :
    (nb094AlphaDummy061 x y) ≠ (nb094AlphaDummy063 x y) := by
  unfold nb094AlphaDummy063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0071 x y) 0)

theorem nb094_alphaDummy_057_ne_068 : nb094AlphaDummy057 ≠ nb094AlphaDummy068 := by
  unfold nb094AlphaDummy068
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0076 0)

theorem nb094_alphaDummy_060_ne_069 (x y : Var) :
    (nb094AlphaDummy060 x y) ≠ (nb094AlphaDummy069 x y) := by
  unfold nb094AlphaDummy069
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0077 x y) 0)

theorem nb094_alphaDummy_057_ne_066 : nb094AlphaDummy057 ≠ nb094AlphaDummy066 := by
  unfold nb094AlphaDummy066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0074 0)

theorem nb094_alphaDummy_060_ne_067 (x y : Var) :
    (nb094AlphaDummy060 x y) ≠ (nb094AlphaDummy067 x y) := by
  unfold nb094AlphaDummy067
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0075 x y) 0)

theorem nb094_alphaDummy_058_ne_070 : nb094AlphaDummy058 ≠ nb094AlphaDummy070 := by
  unfold nb094AlphaDummy070
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0080 0)

theorem nb094_alphaDummy_061_ne_071 (x y : Var) :
    (nb094AlphaDummy061 x y) ≠ (nb094AlphaDummy071 x y) := by
  unfold nb094AlphaDummy071
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0081 x y) 0)

theorem nb094_alphaDummy_058_ne_066 : nb094AlphaDummy058 ≠ nb094AlphaDummy066 := by
  unfold nb094AlphaDummy066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb094_support_mem_0078 0)

theorem nb094_alphaDummy_061_ne_067 (x y : Var) :
    (nb094AlphaDummy061 x y) ≠ (nb094AlphaDummy067 x y) := by
  unfold nb094AlphaDummy067
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb094_support_mem_0079 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb094_split_alpha_0002`. -/
@[expose]
noncomputable def nb094SplitAlpha0002 (x : Var) (y : Var) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb094AlphaDummy012), (nb094AlphaDummy013 x y)),
        ((nb094AlphaDummy010), (nb094AlphaDummy011 x y)),
        ((nb094AlphaDummy002), (nb094AlphaDummy003 x y)),
        ((nb094AlphaDummy001), y), ((nb094AlphaDummy000), x),
        ((nb094AlphaDummy004), (nb094AlphaDummy005 x y))]
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy012))
          (Class.cab (nb094AlphaDummy006) (synWrex (nb094AlphaDummy007)
              (synCop (Class.cv (nb094AlphaDummy000)) (Class.cv (nb094AlphaDummy001)))
              (Wff.classEq (Class.cv (nb094AlphaDummy006))
                (synCphi (Class.cv (nb094AlphaDummy007))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb094AlphaDummy012)) (Class.cab (nb094AlphaDummy006)
              (synWrex (nb094AlphaDummy007) (synCop (Class.cv (nb094AlphaDummy000))
                  (Class.cv (nb094AlphaDummy001)))
                (Wff.classEq (Class.cv (nb094AlphaDummy006))
                  (synCphi (Class.cv (nb094AlphaDummy007)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb094AlphaDummy013 x y))
          (Class.cab (nb094AlphaDummy008 x y)
            (synWrex (nb094AlphaDummy009 x y) (synCop (Class.cv x) (Class.cv y))
              (Wff.classEq (Class.cv (nb094AlphaDummy008 x y))
                (synCphi (Class.cv (nb094AlphaDummy009 x y))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb094AlphaDummy013 x y))
            (Class.cab (nb094AlphaDummy008 x y)
              (synWrex (nb094AlphaDummy009 x y) (synCop (Class.cv x) (Class.cv y))
                (Wff.classEq (Class.cv (nb094AlphaDummy008 x y))
                  (synCphi (Class.cv (nb094AlphaDummy009 x y))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg (TAlphaWff.neg (nb094SplitAlpha0000 x y dv_x_y))) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_001_ne_015 (nb094_alphaDummy_y_ne_017 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_014 (nb094_alphaDummy_y_ne_016 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_044 (nb094_alphaDummy_y_ne_045 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_018 (nb094_alphaDummy_y_ne_019 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_007 (nb094_alphaDummy_y_ne_009 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_006 (nb094_alphaDummy_y_ne_008 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_012 (nb094_alphaDummy_y_ne_013 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_010 (nb094_alphaDummy_y_ne_011 x y) <|
          TAlphaVar.there nb094_alphaDummy_001_ne_002 (nb094_alphaDummy_y_ne_003 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb094AlphaDummy000))).fv ∪ ((Class.cv
                (nb094AlphaDummy001))).fv) (by decide))
            (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.neg (nb094SplitAlpha0001 x y)) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCop (Class.cv (nb094AlphaDummy000)) (Class.cv
            (nb094AlphaDummy001)))).fv ∪ ((Class.cv (nb094AlphaDummy002))).fv) (by decide))
        (freshVar_injective (((synCop (Class.cv x) (Class.cv y))).fv ∪ ((Class.cv
            (nb094AlphaDummy003 x y))).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_007_ne_050 (nb094_alphaDummy_009_ne_052 x y) <|
      TAlphaVar.there nb094_alphaDummy_007_ne_051 (nb094_alphaDummy_009_ne_053 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb094AlphaDummy007))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb094AlphaDummy009 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_050_ne_057 (nb094_alphaDummy_052_ne_060 x y) <|
              TAlphaVar.there nb094_alphaDummy_050_ne_056 (nb094_alphaDummy_052_ne_059 x y) <|
              TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb094_alphaDummy_057_ne_064
                        (nb094_alphaDummy_060_ne_065 x y) <| TAlphaVar.there
                        nb094_alphaDummy_057_ne_062 (nb094_alphaDummy_060_ne_063 x y) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb094_alphaDummy_058_ne_064 (nb094_alphaDummy_061_ne_065 x y) <|
                  TAlphaVar.there nb094_alphaDummy_058_ne_062 (nb094_alphaDummy_061_ne_063 x y) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb094_alphaDummy_057_ne_068 (nb094_alphaDummy_060_ne_069 x y) <|
              TAlphaVar.there nb094_alphaDummy_057_ne_066 (nb094_alphaDummy_060_ne_067 x y) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb094AlphaDummy050))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb094AlphaDummy052 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_058_ne_070 (nb094_alphaDummy_061_ne_071 x y) <|
          TAlphaVar.there nb094_alphaDummy_058_ne_066 (nb094_alphaDummy_061_ne_067 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb094_alphaDummy_050_ne_054 (nb094_alphaDummy_052_ne_055 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
