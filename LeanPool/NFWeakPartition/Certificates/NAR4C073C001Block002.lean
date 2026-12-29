/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C073C001Block001

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C073C001Part004`. -/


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

theorem nb073_alphaDummy_000_ne_015 : nb073AlphaDummy000 ≠ nb073AlphaDummy015 := by
  unfold nb073AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0014 1)

theorem nb073_alphaDummy_x_ne_017 (x y : Var) : x ≠ (nb073AlphaDummy017 x y) := by
  unfold nb073AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0016 x y) 1)

theorem nb073_alphaDummy_000_ne_014 : nb073AlphaDummy000 ≠ nb073AlphaDummy014 := by
  unfold nb073AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0014 0)

theorem nb073_alphaDummy_x_ne_016 (x y : Var) : x ≠ (nb073AlphaDummy016 x y) := by
  unfold nb073AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0016 x y) 0)

theorem nb073_alphaDummy_000_ne_020 : nb073AlphaDummy000 ≠ nb073AlphaDummy020 := by
  unfold nb073AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0018 0)

theorem nb073_alphaDummy_x_ne_021 (x y : Var) : x ≠ (nb073AlphaDummy021 x y) := by
  unfold nb073AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0019 x y) 0)

theorem nb073_alphaDummy_000_ne_018 : nb073AlphaDummy000 ≠ nb073AlphaDummy018 := by
  unfold nb073AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0015 0)

theorem nb073_alphaDummy_x_ne_019 (x y : Var) : x ≠ (nb073AlphaDummy019 x y) := by
  unfold nb073AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0017 x y) 0)

theorem nb073_alphaDummy_000_ne_007 : nb073AlphaDummy000 ≠ nb073AlphaDummy007 := by
  unfold nb073AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0008 1)

theorem nb073_alphaDummy_x_ne_009 (x y : Var) : x ≠ (nb073AlphaDummy009 x y) := by
  unfold nb073AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0010 x y) 1)

theorem nb073_alphaDummy_000_ne_006 : nb073AlphaDummy000 ≠ nb073AlphaDummy006 := by
  unfold nb073AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0008 0)

theorem nb073_alphaDummy_x_ne_008 (x y : Var) : x ≠ (nb073AlphaDummy008 x y) := by
  unfold nb073AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0010 x y) 0)

theorem nb073_alphaDummy_000_ne_012 : nb073AlphaDummy000 ≠ nb073AlphaDummy012 := by
  unfold nb073AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0012 0)

theorem nb073_alphaDummy_x_ne_013 (x y : Var) : x ≠ (nb073AlphaDummy013 x y) := by
  unfold nb073AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0013 x y) 0)

theorem nb073_alphaDummy_000_ne_010 : nb073AlphaDummy000 ≠ nb073AlphaDummy010 := by
  unfold nb073AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0009 0)

theorem nb073_alphaDummy_x_ne_011 (x y : Var) : x ≠ (nb073AlphaDummy011 x y) := by
  unfold nb073AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0011 x y) 0)

theorem nb073_alphaDummy_000_ne_002 : nb073AlphaDummy000 ≠ nb073AlphaDummy002 := by
  unfold nb073AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0006 0)

theorem nb073_alphaDummy_x_ne_003 (x y : Var) : x ≠ (nb073AlphaDummy003 x y) := by
  unfold nb073AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0007 x y) 0)

theorem nb073_alphaDummy_015_ne_022 : nb073AlphaDummy015 ≠ nb073AlphaDummy022 := by
  unfold nb073AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0020 0)

theorem nb073_alphaDummy_017_ne_024 (x y : Var) :
    (nb073AlphaDummy017 x y) ≠ (nb073AlphaDummy024 x y) := by
  unfold nb073AlphaDummy024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0021 x y) 0)

theorem nb073_alphaDummy_015_ne_023 : nb073AlphaDummy015 ≠ nb073AlphaDummy023 := by
  unfold nb073AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0020 1)

theorem nb073_alphaDummy_017_ne_025 (x y : Var) :
    (nb073AlphaDummy017 x y) ≠ (nb073AlphaDummy025 x y) := by
  unfold nb073AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0021 x y) 1)

theorem nb073_alphaDummy_022_ne_029 : nb073AlphaDummy022 ≠ nb073AlphaDummy029 := by
  unfold nb073AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0024 1)

theorem nb073_alphaDummy_024_ne_032 (x y : Var) :
    (nb073AlphaDummy024 x y) ≠ (nb073AlphaDummy032 x y) := by
  unfold nb073AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0025 x y) 1)

theorem nb073_alphaDummy_022_ne_028 : nb073AlphaDummy022 ≠ nb073AlphaDummy028 := by
  unfold nb073AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0024 0)

theorem nb073_alphaDummy_024_ne_031 (x y : Var) :
    (nb073AlphaDummy024 x y) ≠ (nb073AlphaDummy031 x y) := by
  unfold nb073AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0025 x y) 0)

theorem nb073_alphaDummy_022_ne_026 : nb073AlphaDummy022 ≠ nb073AlphaDummy026 := by
  unfold nb073AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0022 0)

theorem nb073_alphaDummy_024_ne_027 (x y : Var) :
    (nb073AlphaDummy024 x y) ≠ (nb073AlphaDummy027 x y) := by
  unfold nb073AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0023 x y) 0)

theorem nb073_alphaDummy_029_ne_036 : nb073AlphaDummy029 ≠ nb073AlphaDummy036 := by
  unfold nb073AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0028 0)

theorem nb073_alphaDummy_032_ne_037 (x y : Var) :
    (nb073AlphaDummy032 x y) ≠ (nb073AlphaDummy037 x y) := by
  unfold nb073AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0029 x y) 0)

theorem nb073_alphaDummy_029_ne_034 : nb073AlphaDummy029 ≠ nb073AlphaDummy034 := by
  unfold nb073AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0026 0)

theorem nb073_alphaDummy_032_ne_035 (x y : Var) :
    (nb073AlphaDummy032 x y) ≠ (nb073AlphaDummy035 x y) := by
  unfold nb073AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0027 x y) 0)

theorem nb073_alphaDummy_030_ne_036 : nb073AlphaDummy030 ≠ nb073AlphaDummy036 := by
  unfold nb073AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0032 0)

theorem nb073_alphaDummy_033_ne_037 (x y : Var) :
    (nb073AlphaDummy033 x y) ≠ (nb073AlphaDummy037 x y) := by
  unfold nb073AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0033 x y) 0)

theorem nb073_alphaDummy_030_ne_034 : nb073AlphaDummy030 ≠ nb073AlphaDummy034 := by
  unfold nb073AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0030 0)

theorem nb073_alphaDummy_033_ne_035 (x y : Var) :
    (nb073AlphaDummy033 x y) ≠ (nb073AlphaDummy035 x y) := by
  unfold nb073AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0031 x y) 0)

theorem nb073_alphaDummy_029_ne_040 : nb073AlphaDummy029 ≠ nb073AlphaDummy040 := by
  unfold nb073AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0036 0)

theorem nb073_alphaDummy_032_ne_041 (x y : Var) :
    (nb073AlphaDummy032 x y) ≠ (nb073AlphaDummy041 x y) := by
  unfold nb073AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0037 x y) 0)

theorem nb073_alphaDummy_029_ne_038 : nb073AlphaDummy029 ≠ nb073AlphaDummy038 := by
  unfold nb073AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0034 0)

theorem nb073_alphaDummy_032_ne_039 (x y : Var) :
    (nb073AlphaDummy032 x y) ≠ (nb073AlphaDummy039 x y) := by
  unfold nb073AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0035 x y) 0)

theorem nb073_alphaDummy_030_ne_042 : nb073AlphaDummy030 ≠ nb073AlphaDummy042 := by
  unfold nb073AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0040 0)

theorem nb073_alphaDummy_033_ne_043 (x y : Var) :
    (nb073AlphaDummy033 x y) ≠ (nb073AlphaDummy043 x y) := by
  unfold nb073AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0041 x y) 0)

theorem nb073_alphaDummy_030_ne_038 : nb073AlphaDummy030 ≠ nb073AlphaDummy038 := by
  unfold nb073AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0038 0)

theorem nb073_alphaDummy_033_ne_039 (x y : Var) :
    (nb073AlphaDummy033 x y) ≠ (nb073AlphaDummy039 x y) := by
  unfold nb073AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0039 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb073_split_alpha_0000`. -/
@[expose]
noncomputable def nb073SplitAlpha0000 (x : Var) (y : Var) (dv_x_y : x ≠ y) :
    TAlphaWff
      [((nb073AlphaDummy020), (nb073AlphaDummy021 x y)),
        ((nb073AlphaDummy018), (nb073AlphaDummy019 x y)),
        ((nb073AlphaDummy007), (nb073AlphaDummy009 x y)),
        ((nb073AlphaDummy006), (nb073AlphaDummy008 x y)),
        ((nb073AlphaDummy012), (nb073AlphaDummy013 x y)),
        ((nb073AlphaDummy010), (nb073AlphaDummy011 x y)),
        ((nb073AlphaDummy002), (nb073AlphaDummy003 x y)),
        ((nb073AlphaDummy001), y), ((nb073AlphaDummy000), x),
        ((nb073AlphaDummy004), (nb073AlphaDummy005 x y))]
      (Wff.imp (Wff.classMem (Class.cv (nb073AlphaDummy020))
          (Class.cab (nb073AlphaDummy014)
            (synWrex (nb073AlphaDummy015) (Class.cv (nb073AlphaDummy000))
              (Wff.classEq (Class.cv (nb073AlphaDummy014))
                (synCphi (Class.cv (nb073AlphaDummy015))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb073AlphaDummy020)) (Class.cab (nb073AlphaDummy014)
              (synWrex (nb073AlphaDummy015) (Class.cv (nb073AlphaDummy000))
                (Wff.classEq (Class.cv (nb073AlphaDummy014))
                  (synCphi (Class.cv (nb073AlphaDummy015)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb073AlphaDummy021 x y))
          (Class.cab (nb073AlphaDummy016 x y)
            (synWrex (nb073AlphaDummy017 x y) (Class.cv x)
              (Wff.classEq (Class.cv (nb073AlphaDummy016 x y))
                (synCphi (Class.cv (nb073AlphaDummy017 x y))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb073AlphaDummy021 x y))
            (Class.cab (nb073AlphaDummy016 x y)
              (synWrex (nb073AlphaDummy017 x y) (Class.cv x)
                (Wff.classEq (Class.cv (nb073AlphaDummy016 x y))
                  (synCphi (Class.cv (nb073AlphaDummy017 x y))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb073_alphaDummy_000_ne_015 (nb073_alphaDummy_x_ne_017 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_014 (nb073_alphaDummy_x_ne_016 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_020 (nb073_alphaDummy_x_ne_021 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_018 (nb073_alphaDummy_x_ne_019 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_007 (nb073_alphaDummy_x_ne_009 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_006 (nb073_alphaDummy_x_ne_008 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_012 (nb073_alphaDummy_x_ne_013 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_010 (nb073_alphaDummy_x_ne_011 x y) <|
      TAlphaVar.there nb073_alphaDummy_000_ne_002 (nb073_alphaDummy_x_ne_003 x y) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb073AlphaDummy000))).fv ∪ ((Class.cv
            (nb073AlphaDummy001))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv y)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb073_alphaDummy_015_ne_022 (nb073_alphaDummy_017_ne_024 x y) <|
      TAlphaVar.there nb073_alphaDummy_015_ne_023 (nb073_alphaDummy_017_ne_025 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb073AlphaDummy015))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb073AlphaDummy017 x y))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb073_alphaDummy_022_ne_029 (nb073_alphaDummy_024_ne_032 x y) <|
              TAlphaVar.there nb073_alphaDummy_022_ne_028 (nb073_alphaDummy_024_ne_031 x y) <|
              TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb073_alphaDummy_029_ne_036
                        (nb073_alphaDummy_032_ne_037 x y) <| TAlphaVar.there
                        nb073_alphaDummy_029_ne_034 (nb073_alphaDummy_032_ne_035 x y) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪
                            ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb073_alphaDummy_030_ne_036 (nb073_alphaDummy_033_ne_037 x y) <|
                  TAlphaVar.there nb073_alphaDummy_030_ne_034 (nb073_alphaDummy_033_ne_035 x y) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb073_alphaDummy_029_ne_040 (nb073_alphaDummy_032_ne_041 x y) <|
              TAlphaVar.there nb073_alphaDummy_029_ne_038 (nb073_alphaDummy_032_ne_039 x y) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb073_alphaDummy_030_ne_042 (nb073_alphaDummy_033_ne_043 x y) <|
          TAlphaVar.there nb073_alphaDummy_030_ne_038 (nb073_alphaDummy_033_ne_039 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C073C001Part005`. -/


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

theorem nb073_alphaDummy_015_ne_048 : nb073AlphaDummy015 ≠ nb073AlphaDummy048 := by
  unfold nb073AlphaDummy048
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0058 0)

theorem nb073_alphaDummy_017_ne_049 (x y : Var) :
    (nb073AlphaDummy017 x y) ≠ (nb073AlphaDummy049 x y) := by
  unfold nb073AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0059 x y) 0)

theorem nb073_alphaDummy_015_ne_046 : nb073AlphaDummy015 ≠ nb073AlphaDummy046 := by
  unfold nb073AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb073_support_mem_0056 0)

theorem nb073_alphaDummy_017_ne_047 (x y : Var) :
    (nb073AlphaDummy017 x y) ≠ (nb073AlphaDummy047 x y) := by
  unfold nb073AlphaDummy047
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb073_support_mem_0057 x y) 0)

/-- Checked nominal proof certificate identified upstream as `nb073_split_alpha_0001`. -/
@[expose]
noncomputable def nb073SplitAlpha0001 (x : Var) (y : Var) :
    TAlphaWff
      [((nb073AlphaDummy046), (nb073AlphaDummy047 x y)),
        ((nb073AlphaDummy015), (nb073AlphaDummy017 x y)),
        ((nb073AlphaDummy014), (nb073AlphaDummy016 x y)),
        ((nb073AlphaDummy044), (nb073AlphaDummy045 x y)),
        ((nb073AlphaDummy018), (nb073AlphaDummy019 x y)),
        ((nb073AlphaDummy007), (nb073AlphaDummy009 x y)),
        ((nb073AlphaDummy006), (nb073AlphaDummy008 x y)),
        ((nb073AlphaDummy012), (nb073AlphaDummy013 x y)),
        ((nb073AlphaDummy010), (nb073AlphaDummy011 x y)),
        ((nb073AlphaDummy002), (nb073AlphaDummy003 x y)),
        ((nb073AlphaDummy001), y), ((nb073AlphaDummy000), x),
        ((nb073AlphaDummy004), (nb073AlphaDummy005 x y))]
      (Wff.imp (Wff.classMem (Class.cv (nb073AlphaDummy046))
          (synCcompl (synCphi (Class.cv (nb073AlphaDummy015))))) (Wff.neg
          (Wff.classMem (Class.cv (nb073AlphaDummy046)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb073AlphaDummy047 x y))
          (synCcompl (synCphi (Class.cv (nb073AlphaDummy017 x y))))) (Wff.neg
          (Wff.classMem (Class.cv (nb073AlphaDummy047 x y))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb073_alphaDummy_015_ne_022 (nb073_alphaDummy_017_ne_024 x y) <|
          TAlphaVar.there nb073_alphaDummy_015_ne_023 (nb073_alphaDummy_017_ne_025 x y) <|
          TAlphaVar.there nb073_alphaDummy_015_ne_048 (nb073_alphaDummy_017_ne_049 x y) <|
          TAlphaVar.there nb073_alphaDummy_015_ne_046 (nb073_alphaDummy_017_ne_047 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb073AlphaDummy015))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb073AlphaDummy017 x y))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb073_alphaDummy_022_ne_029 (nb073_alphaDummy_024_ne_032 x y) <|
                  TAlphaVar.there nb073_alphaDummy_022_ne_028 (nb073_alphaDummy_024_ne_031 x y) <|
                  TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb073_alphaDummy_029_ne_036
                            (nb073_alphaDummy_032_ne_037 x y) <| TAlphaVar.there
                            nb073_alphaDummy_029_ne_034 (nb073_alphaDummy_032_ne_035 x y) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there nb073_alphaDummy_030_ne_036
                        (nb073_alphaDummy_033_ne_037 x y) <| TAlphaVar.there
                        nb073_alphaDummy_030_ne_034 (nb073_alphaDummy_033_ne_035 x y) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb073_alphaDummy_029_ne_040 (nb073_alphaDummy_032_ne_041 x y) <|
                  TAlphaVar.there nb073_alphaDummy_029_ne_038 (nb073_alphaDummy_032_ne_039 x y) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb073AlphaDummy022))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb073AlphaDummy024 x y))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb073_alphaDummy_030_ne_042 (nb073_alphaDummy_033_ne_043 x y) <|
              TAlphaVar.there nb073_alphaDummy_030_ne_038 (nb073_alphaDummy_033_ne_039 x y) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb073_alphaDummy_022_ne_026 (nb073_alphaDummy_024_ne_027 x y) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
