/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4C074C001Block001

/-! NF weak partition development: NAR4C074C001Part005. -/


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

theorem nb074_alphaDummy_001_ne_006 : nb074AlphaDummy001 ≠ nb074AlphaDummy006 := by
  unfold nb074AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0034 1)

theorem nb074_alphaDummy_002_ne_008 (x : Var) :
    (nb074AlphaDummy002 x) ≠ (nb074AlphaDummy008 x) := by
  unfold nb074AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0036 x) 1)

theorem nb074_alphaDummy_001_ne_005 : nb074AlphaDummy001 ≠ nb074AlphaDummy005 := by
  unfold nb074AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0034 0)

theorem nb074_alphaDummy_002_ne_007 (x : Var) :
    (nb074AlphaDummy002 x) ≠ (nb074AlphaDummy007 x) := by
  unfold nb074AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0036 x) 0)

theorem nb074_alphaDummy_001_ne_035 : nb074AlphaDummy001 ≠ nb074AlphaDummy035 := by
  unfold nb074AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0038 0)

theorem nb074_alphaDummy_002_ne_036 (x : Var) :
    (nb074AlphaDummy002 x) ≠ (nb074AlphaDummy036 x) := by
  unfold nb074AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0039 x) 0)

theorem nb074_alphaDummy_001_ne_009 : nb074AlphaDummy001 ≠ nb074AlphaDummy009 := by
  unfold nb074AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0035 0)

theorem nb074_alphaDummy_002_ne_010 (x : Var) :
    (nb074AlphaDummy002 x) ≠ (nb074AlphaDummy010 x) := by
  unfold nb074AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0037 x) 0)

theorem nb074_alphaDummy_006_ne_013 : nb074AlphaDummy006 ≠ nb074AlphaDummy013 := by
  unfold nb074AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0012 0)

theorem nb074_alphaDummy_008_ne_015 (x : Var) :
    (nb074AlphaDummy008 x) ≠ (nb074AlphaDummy015 x) := by
  unfold nb074AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0013 x) 0)

theorem nb074_alphaDummy_006_ne_014 : nb074AlphaDummy006 ≠ nb074AlphaDummy014 := by
  unfold nb074AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0012 1)

theorem nb074_alphaDummy_008_ne_016 (x : Var) :
    (nb074AlphaDummy008 x) ≠ (nb074AlphaDummy016 x) := by
  unfold nb074AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0013 x) 1)

theorem nb074_alphaDummy_006_ne_039 : nb074AlphaDummy006 ≠ nb074AlphaDummy039 := by
  unfold nb074AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0042 0)

theorem nb074_alphaDummy_008_ne_040 (x : Var) :
    (nb074AlphaDummy008 x) ≠ (nb074AlphaDummy040 x) := by
  unfold nb074AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0043 x) 0)

theorem nb074_alphaDummy_006_ne_037 : nb074AlphaDummy006 ≠ nb074AlphaDummy037 := by
  unfold nb074AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0040 0)

theorem nb074_alphaDummy_008_ne_038 (x : Var) :
    (nb074AlphaDummy008 x) ≠ (nb074AlphaDummy038 x) := by
  unfold nb074AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0041 x) 0)

theorem nb074_alphaDummy_013_ne_020 : nb074AlphaDummy013 ≠ nb074AlphaDummy020 := by
  unfold nb074AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0016 1)

theorem nb074_alphaDummy_015_ne_023 (x : Var) :
    (nb074AlphaDummy015 x) ≠ (nb074AlphaDummy023 x) := by
  unfold nb074AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0017 x) 1)

theorem nb074_alphaDummy_013_ne_019 : nb074AlphaDummy013 ≠ nb074AlphaDummy019 := by
  unfold nb074AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0016 0)

theorem nb074_alphaDummy_015_ne_022 (x : Var) :
    (nb074AlphaDummy015 x) ≠ (nb074AlphaDummy022 x) := by
  unfold nb074AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0017 x) 0)

theorem nb074_alphaDummy_013_ne_017 : nb074AlphaDummy013 ≠ nb074AlphaDummy017 := by
  unfold nb074AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0014 0)

theorem nb074_alphaDummy_015_ne_018 (x : Var) :
    (nb074AlphaDummy015 x) ≠ (nb074AlphaDummy018 x) := by
  unfold nb074AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0015 x) 0)

theorem nb074_alphaDummy_020_ne_027 : nb074AlphaDummy020 ≠ nb074AlphaDummy027 := by
  unfold nb074AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0020 0)

theorem nb074_alphaDummy_023_ne_028 (x : Var) :
    (nb074AlphaDummy023 x) ≠ (nb074AlphaDummy028 x) := by
  unfold nb074AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0021 x) 0)

theorem nb074_alphaDummy_020_ne_025 : nb074AlphaDummy020 ≠ nb074AlphaDummy025 := by
  unfold nb074AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0018 0)

theorem nb074_alphaDummy_023_ne_026 (x : Var) :
    (nb074AlphaDummy023 x) ≠ (nb074AlphaDummy026 x) := by
  unfold nb074AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0019 x) 0)

theorem nb074_alphaDummy_021_ne_027 : nb074AlphaDummy021 ≠ nb074AlphaDummy027 := by
  unfold nb074AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0024 0)

theorem nb074_alphaDummy_024_ne_028 (x : Var) :
    (nb074AlphaDummy024 x) ≠ (nb074AlphaDummy028 x) := by
  unfold nb074AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0025 x) 0)

theorem nb074_alphaDummy_021_ne_025 : nb074AlphaDummy021 ≠ nb074AlphaDummy025 := by
  unfold nb074AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0022 0)

theorem nb074_alphaDummy_024_ne_026 (x : Var) :
    (nb074AlphaDummy024 x) ≠ (nb074AlphaDummy026 x) := by
  unfold nb074AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0023 x) 0)

theorem nb074_alphaDummy_020_ne_031 : nb074AlphaDummy020 ≠ nb074AlphaDummy031 := by
  unfold nb074AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0028 0)

theorem nb074_alphaDummy_023_ne_032 (x : Var) :
    (nb074AlphaDummy023 x) ≠ (nb074AlphaDummy032 x) := by
  unfold nb074AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0029 x) 0)

theorem nb074_alphaDummy_020_ne_029 : nb074AlphaDummy020 ≠ nb074AlphaDummy029 := by
  unfold nb074AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0026 0)

theorem nb074_alphaDummy_023_ne_030 (x : Var) :
    (nb074AlphaDummy023 x) ≠ (nb074AlphaDummy030 x) := by
  unfold nb074AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0027 x) 0)

theorem nb074_alphaDummy_021_ne_033 : nb074AlphaDummy021 ≠ nb074AlphaDummy033 := by
  unfold nb074AlphaDummy033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0032 0)

theorem nb074_alphaDummy_024_ne_034 (x : Var) :
    (nb074AlphaDummy024 x) ≠ (nb074AlphaDummy034 x) := by
  unfold nb074AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0033 x) 0)

theorem nb074_alphaDummy_021_ne_029 : nb074AlphaDummy021 ≠ nb074AlphaDummy029 := by
  unfold nb074AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0030 0)

theorem nb074_alphaDummy_024_ne_030 (x : Var) :
    (nb074AlphaDummy024 x) ≠ (nb074AlphaDummy030 x) := by
  unfold nb074AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0031 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb074_split_alpha_0000`. -/
@[expose]
noncomputable def nb074SplitAlpha0000 (x : Var) :
    TAlphaWff
      [((nb074AlphaDummy035), (nb074AlphaDummy036 x)),
        ((nb074AlphaDummy009), (nb074AlphaDummy010 x)),
        ((nb074AlphaDummy001), (nb074AlphaDummy002 x)),
        ((nb074AlphaDummy000), x),
        ((nb074AlphaDummy003), (nb074AlphaDummy004 x))]
      (Wff.neg (Wff.classMem (Class.cv (nb074AlphaDummy035))
          (Class.cab (nb074AlphaDummy005)
            (synWrex (nb074AlphaDummy006) (Class.cv (nb074AlphaDummy001))
              (Wff.classEq (Class.cv (nb074AlphaDummy005))
                (synCun (synCphi (Class.cv (nb074AlphaDummy006))) (synCsn (synC0c))))))))
      (Wff.neg (Wff.classMem (Class.cv (nb074AlphaDummy036 x))
          (Class.cab (nb074AlphaDummy007 x)
            (synWrex (nb074AlphaDummy008 x) (Class.cv (nb074AlphaDummy002 x))
              (Wff.classEq (Class.cv (nb074AlphaDummy007 x))
                (synCun (synCphi (Class.cv (nb074AlphaDummy008 x)))
                  (synCsn (synC0c)))))))) :=
  TAlphaWff.neg <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there nb074_alphaDummy_001_ne_006 (nb074_alphaDummy_002_ne_008 x) <|
      TAlphaVar.there nb074_alphaDummy_001_ne_005 (nb074_alphaDummy_002_ne_007 x) <|
      TAlphaVar.there nb074_alphaDummy_001_ne_035 (nb074_alphaDummy_002_ne_036 x) <|
      TAlphaVar.there nb074_alphaDummy_001_ne_009 (nb074_alphaDummy_002_ne_010 x) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb074AlphaDummy000))).fv ∪ ((Class.cv
            (nb074AlphaDummy001))).fv) (by decide))
        (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv (nb074AlphaDummy002 x))).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_006_ne_013 (nb074_alphaDummy_008_ne_015 x) <|
          TAlphaVar.there nb074_alphaDummy_006_ne_014 (nb074_alphaDummy_008_ne_016 x) <|
          TAlphaVar.there nb074_alphaDummy_006_ne_039 (nb074_alphaDummy_008_ne_040 x) <|
          TAlphaVar.there nb074_alphaDummy_006_ne_037 (nb074_alphaDummy_008_ne_038 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb074AlphaDummy006))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb074AlphaDummy008 x))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb074_alphaDummy_013_ne_020 (nb074_alphaDummy_015_ne_023 x) <|
                  TAlphaVar.there nb074_alphaDummy_013_ne_019 (nb074_alphaDummy_015_ne_022 x) <|
                  TAlphaVar.there nb074_alphaDummy_013_ne_017 (nb074_alphaDummy_015_ne_018 x) <|
                  TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there nb074_alphaDummy_020_ne_027
                            (nb074_alphaDummy_023_ne_028 x) <| TAlphaVar.there
                            nb074_alphaDummy_020_ne_025 (nb074_alphaDummy_023_ne_026 x) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb074_alphaDummy_021_ne_027 (nb074_alphaDummy_024_ne_028 x) <|
                      TAlphaVar.there nb074_alphaDummy_021_ne_025 (nb074_alphaDummy_024_ne_026 x) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there nb074_alphaDummy_020_ne_031 (nb074_alphaDummy_023_ne_032 x) <|
                  TAlphaVar.there nb074_alphaDummy_020_ne_029 (nb074_alphaDummy_023_ne_030 x) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪ ((synC1c)).fv) (by
                        decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there nb074_alphaDummy_021_ne_033 (nb074_alphaDummy_024_ne_034 x) <|
              TAlphaVar.there nb074_alphaDummy_021_ne_029 (nb074_alphaDummy_024_ne_030 x) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there nb074_alphaDummy_013_ne_017 (nb074_alphaDummy_015_ne_018 x) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_013_ne_017 (nb074_alphaDummy_015_ne_018 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_013_ne_017 (nb074_alphaDummy_015_ne_018 x) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
