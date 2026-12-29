/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C078C001Block009

/-! Nominal proof certificates grouped in dependency order. -/


public section

/-! Certificates from `NAR4C078C001Part032`. -/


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

theorem nb078_alphaDummy_009_ne_018 : nb078AlphaDummy009 ≠ nb078AlphaDummy018 := by
  unfold nb078AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0004 1)

theorem nb078_alphaDummy_012_ne_020 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy020 f) := by
  unfold nb078AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0006 f) 1)

theorem nb078_alphaDummy_009_ne_017 : nb078AlphaDummy009 ≠ nb078AlphaDummy017 := by
  unfold nb078AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0004 0)

theorem nb078_alphaDummy_012_ne_019 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy019 f) := by
  unfold nb078AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0006 f) 0)

theorem nb078_alphaDummy_009_ne_023 : nb078AlphaDummy009 ≠ nb078AlphaDummy023 := by
  unfold nb078AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0008 0)

theorem nb078_alphaDummy_012_ne_024 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy024 f) := by
  unfold nb078AlphaDummy024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0009 f) 0)

theorem nb078_alphaDummy_009_ne_021 : nb078AlphaDummy009 ≠ nb078AlphaDummy021 := by
  unfold nb078AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0005 0)

theorem nb078_alphaDummy_012_ne_022 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy022 f) := by
  unfold nb078AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0007 f) 0)

theorem nb078_alphaDummy_018_ne_025 : nb078AlphaDummy018 ≠ nb078AlphaDummy025 := by
  unfold nb078AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0010 0)

theorem nb078_alphaDummy_020_ne_027 (f : Var) :
    (nb078AlphaDummy020 f) ≠ (nb078AlphaDummy027 f) := by
  unfold nb078AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0011 f) 0)

theorem nb078_alphaDummy_018_ne_026 : nb078AlphaDummy018 ≠ nb078AlphaDummy026 := by
  unfold nb078AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0010 1)

theorem nb078_alphaDummy_020_ne_028 (f : Var) :
    (nb078AlphaDummy020 f) ≠ (nb078AlphaDummy028 f) := by
  unfold nb078AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0011 f) 1)

theorem nb078_alphaDummy_025_ne_032 : nb078AlphaDummy025 ≠ nb078AlphaDummy032 := by
  unfold nb078AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0014 1)

theorem nb078_alphaDummy_027_ne_035 (f : Var) :
    (nb078AlphaDummy027 f) ≠ (nb078AlphaDummy035 f) := by
  unfold nb078AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0015 f) 1)

theorem nb078_alphaDummy_025_ne_031 : nb078AlphaDummy025 ≠ nb078AlphaDummy031 := by
  unfold nb078AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0014 0)

theorem nb078_alphaDummy_027_ne_034 (f : Var) :
    (nb078AlphaDummy027 f) ≠ (nb078AlphaDummy034 f) := by
  unfold nb078AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0015 f) 0)

theorem nb078_alphaDummy_025_ne_029 : nb078AlphaDummy025 ≠ nb078AlphaDummy029 := by
  unfold nb078AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0012 0)

theorem nb078_alphaDummy_027_ne_030 (f : Var) :
    (nb078AlphaDummy027 f) ≠ (nb078AlphaDummy030 f) := by
  unfold nb078AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0013 f) 0)

theorem nb078_alphaDummy_032_ne_039 : nb078AlphaDummy032 ≠ nb078AlphaDummy039 := by
  unfold nb078AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0018 0)

theorem nb078_alphaDummy_035_ne_040 (f : Var) :
    (nb078AlphaDummy035 f) ≠ (nb078AlphaDummy040 f) := by
  unfold nb078AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0019 f) 0)

theorem nb078_alphaDummy_032_ne_037 : nb078AlphaDummy032 ≠ nb078AlphaDummy037 := by
  unfold nb078AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0016 0)

theorem nb078_alphaDummy_035_ne_038 (f : Var) :
    (nb078AlphaDummy035 f) ≠ (nb078AlphaDummy038 f) := by
  unfold nb078AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0017 f) 0)

theorem nb078_alphaDummy_033_ne_039 : nb078AlphaDummy033 ≠ nb078AlphaDummy039 := by
  unfold nb078AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0022 0)

theorem nb078_alphaDummy_036_ne_040 (f : Var) :
    (nb078AlphaDummy036 f) ≠ (nb078AlphaDummy040 f) := by
  unfold nb078AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0023 f) 0)

theorem nb078_alphaDummy_033_ne_037 : nb078AlphaDummy033 ≠ nb078AlphaDummy037 := by
  unfold nb078AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0020 0)

theorem nb078_alphaDummy_036_ne_038 (f : Var) :
    (nb078AlphaDummy036 f) ≠ (nb078AlphaDummy038 f) := by
  unfold nb078AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0021 f) 0)

theorem nb078_alphaDummy_032_ne_043 : nb078AlphaDummy032 ≠ nb078AlphaDummy043 := by
  unfold nb078AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0026 0)

theorem nb078_alphaDummy_035_ne_044 (f : Var) :
    (nb078AlphaDummy035 f) ≠ (nb078AlphaDummy044 f) := by
  unfold nb078AlphaDummy044
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0027 f) 0)

theorem nb078_alphaDummy_032_ne_041 : nb078AlphaDummy032 ≠ nb078AlphaDummy041 := by
  unfold nb078AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0024 0)

theorem nb078_alphaDummy_035_ne_042 (f : Var) :
    (nb078AlphaDummy035 f) ≠ (nb078AlphaDummy042 f) := by
  unfold nb078AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0025 f) 0)

theorem nb078_alphaDummy_033_ne_045 : nb078AlphaDummy033 ≠ nb078AlphaDummy045 := by
  unfold nb078AlphaDummy045
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0030 0)

theorem nb078_alphaDummy_036_ne_046 (f : Var) :
    (nb078AlphaDummy036 f) ≠ (nb078AlphaDummy046 f) := by
  unfold nb078AlphaDummy046
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0031 f) 0)

theorem nb078_alphaDummy_033_ne_041 : nb078AlphaDummy033 ≠ nb078AlphaDummy041 := by
  unfold nb078AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0028 0)

theorem nb078_alphaDummy_036_ne_042 (f : Var) :
    (nb078AlphaDummy036 f) ≠ (nb078AlphaDummy042 f) := by
  unfold nb078AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0029 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0000`. -/
@[expose]
noncomputable def nb078SplitAlpha0000 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy023), (nb078AlphaDummy024 f)),
        ((nb078AlphaDummy021), (nb078AlphaDummy022 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy023))
          (Class.cab (nb078AlphaDummy017)
            (synWrex (nb078AlphaDummy018) (Class.cv (nb078AlphaDummy009))
              (Wff.classEq (Class.cv (nb078AlphaDummy017))
                (synCphi (Class.cv (nb078AlphaDummy018))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy023)) (Class.cab (nb078AlphaDummy017)
              (synWrex (nb078AlphaDummy018) (Class.cv (nb078AlphaDummy009))
                (Wff.classEq (Class.cv (nb078AlphaDummy017))
                  (synCphi (Class.cv (nb078AlphaDummy018)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy024 f))
          (Class.cab (nb078AlphaDummy019 f)
            (synWrex (nb078AlphaDummy020 f) (Class.cv (nb078AlphaDummy012 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy019 f))
                (synCphi (Class.cv (nb078AlphaDummy020 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy024 f))
            (Class.cab (nb078AlphaDummy019 f)
              (synWrex (nb078AlphaDummy020 f) (Class.cv (nb078AlphaDummy012 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy019 f))
                  (synCphi (Class.cv (nb078AlphaDummy020 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_009_ne_018 (nb078_alphaDummy_012_ne_020 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_017 (nb078_alphaDummy_012_ne_019 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_023 (nb078_alphaDummy_012_ne_024 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_021 (nb078_alphaDummy_012_ne_022 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
            (nb078AlphaDummy010))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv (nb078AlphaDummy013
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_018_ne_025 (nb078_alphaDummy_020_ne_027 f) <|
      TAlphaVar.there nb078_alphaDummy_018_ne_026 (nb078_alphaDummy_020_ne_028 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy018))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy020 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_025_ne_032 (nb078_alphaDummy_027_ne_035 f) <|
              TAlphaVar.there nb078_alphaDummy_025_ne_031 (nb078_alphaDummy_027_ne_034 f) <|
              TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_032_ne_039 (nb078_alphaDummy_035_ne_040 f) <|
                      TAlphaVar.there nb078_alphaDummy_032_ne_037 (nb078_alphaDummy_035_ne_038 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_033_ne_039 (nb078_alphaDummy_036_ne_040 f) <|
                  TAlphaVar.there nb078_alphaDummy_033_ne_037 (nb078_alphaDummy_036_ne_038 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_032_ne_043 (nb078_alphaDummy_035_ne_044 f) <|
              TAlphaVar.there nb078_alphaDummy_032_ne_041 (nb078_alphaDummy_035_ne_042 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_033_ne_045 (nb078_alphaDummy_036_ne_046 f) <|
          TAlphaVar.there nb078_alphaDummy_033_ne_041 (nb078_alphaDummy_036_ne_042 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part033`. -/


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

theorem nb078_alphaDummy_018_ne_051 : nb078AlphaDummy018 ≠ nb078AlphaDummy051 := by
  unfold nb078AlphaDummy051
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0040 0)

theorem nb078_alphaDummy_020_ne_052 (f : Var) :
    (nb078AlphaDummy020 f) ≠ (nb078AlphaDummy052 f) := by
  unfold nb078AlphaDummy052
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0041 f) 0)

theorem nb078_alphaDummy_018_ne_049 : nb078AlphaDummy018 ≠ nb078AlphaDummy049 := by
  unfold nb078AlphaDummy049
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0038 0)

theorem nb078_alphaDummy_020_ne_050 (f : Var) :
    (nb078AlphaDummy020 f) ≠ (nb078AlphaDummy050 f) := by
  unfold nb078AlphaDummy050
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0039 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0001`. -/
@[expose]
noncomputable def nb078SplitAlpha0001 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy049), (nb078AlphaDummy050 f)),
        ((nb078AlphaDummy018), (nb078AlphaDummy020 f)),
        ((nb078AlphaDummy017), (nb078AlphaDummy019 f)),
        ((nb078AlphaDummy047), (nb078AlphaDummy048 f)),
        ((nb078AlphaDummy021), (nb078AlphaDummy022 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy049))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy018))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy049)) (synCcompl (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy050 f))
          (synCcompl (synCphi (Class.cv (nb078AlphaDummy020 f))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy050 f))
            (synCcompl (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_018_ne_025 (nb078_alphaDummy_020_ne_027 f) <|
          TAlphaVar.there nb078_alphaDummy_018_ne_026 (nb078_alphaDummy_020_ne_028 f) <|
          TAlphaVar.there nb078_alphaDummy_018_ne_051 (nb078_alphaDummy_020_ne_052 f) <|
          TAlphaVar.there nb078_alphaDummy_018_ne_049 (nb078_alphaDummy_020_ne_050 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb078AlphaDummy018))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb078AlphaDummy020 f))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_025_ne_032 (nb078_alphaDummy_027_ne_035 f) <|
                  TAlphaVar.there nb078_alphaDummy_025_ne_031 (nb078_alphaDummy_027_ne_034 f) <|
                  TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb078_alphaDummy_032_ne_039
                            (nb078_alphaDummy_035_ne_040 f) <| TAlphaVar.there
                            nb078_alphaDummy_032_ne_037 (nb078_alphaDummy_035_ne_038 f) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_033_ne_039 (nb078_alphaDummy_036_ne_040 f) <|
                      TAlphaVar.there nb078_alphaDummy_033_ne_037 (nb078_alphaDummy_036_ne_038 f) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_032_ne_043 (nb078_alphaDummy_035_ne_044 f) <|
                  TAlphaVar.there nb078_alphaDummy_032_ne_041 (nb078_alphaDummy_035_ne_042 f) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb078AlphaDummy025))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb078AlphaDummy027 f))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_033_ne_045 (nb078_alphaDummy_036_ne_046 f) <|
              TAlphaVar.there nb078_alphaDummy_033_ne_041 (nb078_alphaDummy_036_ne_042 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_025_ne_029 (nb078_alphaDummy_027_ne_030 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end

/-! Certificates from `NAR4C078C001Part034`. -/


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

theorem nb078_alphaDummy_009_ne_054 : nb078AlphaDummy009 ≠ nb078AlphaDummy054 := by
  unfold nb078AlphaDummy054
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0042 1)

theorem nb078_alphaDummy_012_ne_056 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy056 f) := by
  unfold nb078AlphaDummy056
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0044 f) 1)

theorem nb078_alphaDummy_009_ne_053 : nb078AlphaDummy009 ≠ nb078AlphaDummy053 := by
  unfold nb078AlphaDummy053
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0042 0)

theorem nb078_alphaDummy_012_ne_055 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy055 f) := by
  unfold nb078AlphaDummy055
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0044 f) 0)

theorem nb078_alphaDummy_009_ne_059 : nb078AlphaDummy009 ≠ nb078AlphaDummy059 := by
  unfold nb078AlphaDummy059
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0046 0)

theorem nb078_alphaDummy_012_ne_060 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy060 f) := by
  unfold nb078AlphaDummy060
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0047 f) 0)

theorem nb078_alphaDummy_009_ne_057 : nb078AlphaDummy009 ≠ nb078AlphaDummy057 := by
  unfold nb078AlphaDummy057
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0043 0)

theorem nb078_alphaDummy_012_ne_058 (f : Var) :
    (nb078AlphaDummy012 f) ≠ (nb078AlphaDummy058 f) := by
  unfold nb078AlphaDummy058
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0045 f) 0)

theorem nb078_alphaDummy_054_ne_061 : nb078AlphaDummy054 ≠ nb078AlphaDummy061 := by
  unfold nb078AlphaDummy061
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0048 0)

theorem nb078_alphaDummy_056_ne_063 (f : Var) :
    (nb078AlphaDummy056 f) ≠ (nb078AlphaDummy063 f) := by
  unfold nb078AlphaDummy063
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0049 f) 0)

theorem nb078_alphaDummy_054_ne_062 : nb078AlphaDummy054 ≠ nb078AlphaDummy062 := by
  unfold nb078AlphaDummy062
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0048 1)

theorem nb078_alphaDummy_056_ne_064 (f : Var) :
    (nb078AlphaDummy056 f) ≠ (nb078AlphaDummy064 f) := by
  unfold nb078AlphaDummy064
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0049 f) 1)

theorem nb078_alphaDummy_061_ne_068 : nb078AlphaDummy061 ≠ nb078AlphaDummy068 := by
  unfold nb078AlphaDummy068
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0052 1)

theorem nb078_alphaDummy_063_ne_071 (f : Var) :
    (nb078AlphaDummy063 f) ≠ (nb078AlphaDummy071 f) := by
  unfold nb078AlphaDummy071
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0053 f) 1)

theorem nb078_alphaDummy_061_ne_067 : nb078AlphaDummy061 ≠ nb078AlphaDummy067 := by
  unfold nb078AlphaDummy067
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0052 0)

theorem nb078_alphaDummy_063_ne_070 (f : Var) :
    (nb078AlphaDummy063 f) ≠ (nb078AlphaDummy070 f) := by
  unfold nb078AlphaDummy070
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0053 f) 0)

theorem nb078_alphaDummy_061_ne_065 : nb078AlphaDummy061 ≠ nb078AlphaDummy065 := by
  unfold nb078AlphaDummy065
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0050 0)

theorem nb078_alphaDummy_063_ne_066 (f : Var) :
    (nb078AlphaDummy063 f) ≠ (nb078AlphaDummy066 f) := by
  unfold nb078AlphaDummy066
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0051 f) 0)

theorem nb078_alphaDummy_068_ne_075 : nb078AlphaDummy068 ≠ nb078AlphaDummy075 := by
  unfold nb078AlphaDummy075
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0056 0)

theorem nb078_alphaDummy_071_ne_076 (f : Var) :
    (nb078AlphaDummy071 f) ≠ (nb078AlphaDummy076 f) := by
  unfold nb078AlphaDummy076
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0057 f) 0)

theorem nb078_alphaDummy_068_ne_073 : nb078AlphaDummy068 ≠ nb078AlphaDummy073 := by
  unfold nb078AlphaDummy073
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0054 0)

theorem nb078_alphaDummy_071_ne_074 (f : Var) :
    (nb078AlphaDummy071 f) ≠ (nb078AlphaDummy074 f) := by
  unfold nb078AlphaDummy074
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0055 f) 0)

theorem nb078_alphaDummy_069_ne_075 : nb078AlphaDummy069 ≠ nb078AlphaDummy075 := by
  unfold nb078AlphaDummy075
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0060 0)

theorem nb078_alphaDummy_072_ne_076 (f : Var) :
    (nb078AlphaDummy072 f) ≠ (nb078AlphaDummy076 f) := by
  unfold nb078AlphaDummy076
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0061 f) 0)

theorem nb078_alphaDummy_069_ne_073 : nb078AlphaDummy069 ≠ nb078AlphaDummy073 := by
  unfold nb078AlphaDummy073
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0058 0)

theorem nb078_alphaDummy_072_ne_074 (f : Var) :
    (nb078AlphaDummy072 f) ≠ (nb078AlphaDummy074 f) := by
  unfold nb078AlphaDummy074
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0059 f) 0)

theorem nb078_alphaDummy_068_ne_079 : nb078AlphaDummy068 ≠ nb078AlphaDummy079 := by
  unfold nb078AlphaDummy079
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0064 0)

theorem nb078_alphaDummy_071_ne_080 (f : Var) :
    (nb078AlphaDummy071 f) ≠ (nb078AlphaDummy080 f) := by
  unfold nb078AlphaDummy080
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0065 f) 0)

theorem nb078_alphaDummy_068_ne_077 : nb078AlphaDummy068 ≠ nb078AlphaDummy077 := by
  unfold nb078AlphaDummy077
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0062 0)

theorem nb078_alphaDummy_071_ne_078 (f : Var) :
    (nb078AlphaDummy071 f) ≠ (nb078AlphaDummy078 f) := by
  unfold nb078AlphaDummy078
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0063 f) 0)

theorem nb078_alphaDummy_069_ne_081 : nb078AlphaDummy069 ≠ nb078AlphaDummy081 := by
  unfold nb078AlphaDummy081
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0068 0)

theorem nb078_alphaDummy_072_ne_082 (f : Var) :
    (nb078AlphaDummy072 f) ≠ (nb078AlphaDummy082 f) := by
  unfold nb078AlphaDummy082
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0069 f) 0)

theorem nb078_alphaDummy_069_ne_077 : nb078AlphaDummy069 ≠ nb078AlphaDummy077 := by
  unfold nb078AlphaDummy077
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb078_support_mem_0066 0)

theorem nb078_alphaDummy_072_ne_078 (f : Var) :
    (nb078AlphaDummy072 f) ≠ (nb078AlphaDummy078 f) := by
  unfold nb078AlphaDummy078
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb078_support_mem_0067 f) 0)

/-- Checked nominal proof certificate identified upstream as `nb078_split_alpha_0002`. -/
@[expose]
noncomputable def nb078SplitAlpha0002 (x : Var) (y : Var) (f : Var) :
    TAlphaWff
      [((nb078AlphaDummy059), (nb078AlphaDummy060 f)),
        ((nb078AlphaDummy057), (nb078AlphaDummy058 f)),
        ((nb078AlphaDummy011), (nb078AlphaDummy014 f)),
        ((nb078AlphaDummy010), (nb078AlphaDummy013 f)),
        ((nb078AlphaDummy009), (nb078AlphaDummy012 f)),
        ((nb078AlphaDummy015), (nb078AlphaDummy016 f)),
        ((nb078AlphaDummy007), (nb078AlphaDummy008 f)),
        ((nb078AlphaDummy005), (nb078AlphaDummy006 f)),
        ((nb078AlphaDummy000), f), ((nb078AlphaDummy004), y),
        ((nb078AlphaDummy003), x)]
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy059))
          (Class.cab (nb078AlphaDummy053)
            (synWrex (nb078AlphaDummy054) (Class.cv (nb078AlphaDummy009))
              (Wff.classEq (Class.cv (nb078AlphaDummy053))
                (synCphi (Class.cv (nb078AlphaDummy054))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy059)) (Class.cab (nb078AlphaDummy053)
              (synWrex (nb078AlphaDummy054) (Class.cv (nb078AlphaDummy009))
                (Wff.classEq (Class.cv (nb078AlphaDummy053))
                  (synCphi (Class.cv (nb078AlphaDummy054)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb078AlphaDummy060 f))
          (Class.cab (nb078AlphaDummy055 f)
            (synWrex (nb078AlphaDummy056 f) (Class.cv (nb078AlphaDummy012 f))
              (Wff.classEq (Class.cv (nb078AlphaDummy055 f))
                (synCphi (Class.cv (nb078AlphaDummy056 f))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb078AlphaDummy060 f))
            (Class.cab (nb078AlphaDummy055 f)
              (synWrex (nb078AlphaDummy056 f) (Class.cv (nb078AlphaDummy012 f))
                (Wff.classEq (Class.cv (nb078AlphaDummy055 f))
                  (synCphi (Class.cv (nb078AlphaDummy056 f))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_009_ne_054 (nb078_alphaDummy_012_ne_056 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_053 (nb078_alphaDummy_012_ne_055 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_059 (nb078_alphaDummy_012_ne_060 f) <|
      TAlphaVar.there nb078_alphaDummy_009_ne_057 (nb078_alphaDummy_012_ne_058 f) <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy000))).fv ∪ ((synCcnv (Class.cv
            (nb078AlphaDummy000)))).fv) (by decide))
        (freshVar_injective (((Class.cv f)).fv ∪ ((synCcnv (Class.cv f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy009))).fv ∪ ((Class.cv
            (nb078AlphaDummy011))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy012 f))).fv ∪ ((Class.cv (nb078AlphaDummy014
            f))).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
  TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_054_ne_061 (nb078_alphaDummy_056_ne_063 f) <|
      TAlphaVar.there nb078_alphaDummy_054_ne_062 (nb078_alphaDummy_056_ne_064 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb078AlphaDummy054))).fv) (by decide))
        (freshVar_injective (((Class.cv (nb078AlphaDummy056 f))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
    (TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_061_ne_068 (nb078_alphaDummy_063_ne_071 f) <|
              TAlphaVar.there nb078_alphaDummy_061_ne_067 (nb078_alphaDummy_063_ne_070 f) <|
              TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
              TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
            (TAlphaWff.classEq
                (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                      TAlphaVar.there nb078_alphaDummy_068_ne_075 (nb078_alphaDummy_071_ne_076 f) <|
                      TAlphaVar.there nb078_alphaDummy_068_ne_073 (nb078_alphaDummy_071_ne_074 f) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb078_alphaDummy_069_ne_075 (nb078_alphaDummy_072_ne_076 f) <|
                  TAlphaVar.there nb078_alphaDummy_069_ne_073 (nb078_alphaDummy_072_ne_074 f) <|
                  TAlphaVar.here _ _ _) <|
              TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <| TAlphaWff.classEq
            (TAlphaClass.cv <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
          TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb078_alphaDummy_068_ne_079 (nb078_alphaDummy_071_ne_080 f) <|
              TAlphaVar.there nb078_alphaDummy_068_ne_077 (nb078_alphaDummy_071_ne_078 f) <|
              TAlphaVar.there
                (freshVar_injective (((Class.cv (nb078AlphaDummy061))).fv ∪ ((synC1c)).fv) (by
                    decide))
                (freshVar_injective (((Class.cv (nb078AlphaDummy063 f))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_069_ne_081 (nb078_alphaDummy_072_ne_082 f) <|
          TAlphaVar.there nb078_alphaDummy_069_ne_077 (nb078_alphaDummy_072_ne_078 f) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
    (TAlphaClass.cv <|
      TAlphaVar.there nb078_alphaDummy_061_ne_065 (nb078_alphaDummy_063_ne_066 f) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired

end
