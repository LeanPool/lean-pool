/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.Certificates.NAR4H5C093M3Part002Block001


/-! NF weak partition development: NAR4H5C093M3Part002. -/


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

theorem nb093_alphaDummy_000_ne_009 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy009 A) := by
  unfold nb093AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0032 A) 1)

theorem nb093_alphaDummy_d_ne_011 (r d : Var) : d ≠ (nb093AlphaDummy011 r d) := by
  unfold nb093AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0034 r d) 1)

theorem nb093_alphaDummy_000_ne_008 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy008 A) := by
  unfold nb093AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0032 A) 0)

theorem nb093_alphaDummy_d_ne_010 (r d : Var) : d ≠ (nb093AlphaDummy010 r d) := by
  unfold nb093AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0034 r d) 0)

theorem nb093_alphaDummy_000_ne_038 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy038 A) := by
  unfold nb093AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0036 A) 0)

theorem nb093_alphaDummy_d_ne_039 (r d : Var) : d ≠ (nb093AlphaDummy039 r d) := by
  unfold nb093AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0037 r d) 0)

theorem nb093_alphaDummy_000_ne_012 (A : Class) :
    (nb093AlphaDummy000 A) ≠ (nb093AlphaDummy012 A) := by
  unfold nb093AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0033 A) 0)

theorem nb093_alphaDummy_d_ne_013 (r d : Var) : d ≠ (nb093AlphaDummy013 r d) := by
  unfold nb093AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0035 r d) 0)

theorem nb093_alphaDummy_009_ne_016 (A : Class) :
    (nb093AlphaDummy009 A) ≠ (nb093AlphaDummy016 A) := by
  unfold nb093AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0010 A) 0)

theorem nb093_alphaDummy_011_ne_018 (r d : Var) :
    (nb093AlphaDummy011 r d) ≠ (nb093AlphaDummy018 r d) := by
  unfold nb093AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0011 r d) 0)

theorem nb093_alphaDummy_009_ne_017 (A : Class) :
    (nb093AlphaDummy009 A) ≠ (nb093AlphaDummy017 A) := by
  unfold nb093AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0010 A) 1)

theorem nb093_alphaDummy_011_ne_019 (r d : Var) :
    (nb093AlphaDummy011 r d) ≠ (nb093AlphaDummy019 r d) := by
  unfold nb093AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0011 r d) 1)

theorem nb093_alphaDummy_009_ne_042 (A : Class) :
    (nb093AlphaDummy009 A) ≠ (nb093AlphaDummy042 A) := by
  unfold nb093AlphaDummy042
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0040 A) 0)

theorem nb093_alphaDummy_011_ne_043 (r d : Var) :
    (nb093AlphaDummy011 r d) ≠ (nb093AlphaDummy043 r d) := by
  unfold nb093AlphaDummy043
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0041 r d) 0)

theorem nb093_alphaDummy_009_ne_040 (A : Class) :
    (nb093AlphaDummy009 A) ≠ (nb093AlphaDummy040 A) := by
  unfold nb093AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0038 A) 0)

theorem nb093_alphaDummy_011_ne_041 (r d : Var) :
    (nb093AlphaDummy011 r d) ≠ (nb093AlphaDummy041 r d) := by
  unfold nb093AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0039 r d) 0)

theorem nb093_alphaDummy_016_ne_023 (A : Class) :
    (nb093AlphaDummy016 A) ≠ (nb093AlphaDummy023 A) := by
  unfold nb093AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0014 A) 1)

theorem nb093_alphaDummy_018_ne_026 (r d : Var) :
    (nb093AlphaDummy018 r d) ≠ (nb093AlphaDummy026 r d) := by
  unfold nb093AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0015 r d) 1)

theorem nb093_alphaDummy_016_ne_022 (A : Class) :
    (nb093AlphaDummy016 A) ≠ (nb093AlphaDummy022 A) := by
  unfold nb093AlphaDummy022
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0014 A) 0)

theorem nb093_alphaDummy_018_ne_025 (r d : Var) :
    (nb093AlphaDummy018 r d) ≠ (nb093AlphaDummy025 r d) := by
  unfold nb093AlphaDummy025
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0015 r d) 0)

theorem nb093_alphaDummy_016_ne_020 (A : Class) :
    (nb093AlphaDummy016 A) ≠ (nb093AlphaDummy020 A) := by
  unfold nb093AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0012 A) 0)

theorem nb093_alphaDummy_018_ne_021 (r d : Var) :
    (nb093AlphaDummy018 r d) ≠ (nb093AlphaDummy021 r d) := by
  unfold nb093AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0013 r d) 0)

theorem nb093_alphaDummy_023_ne_030 (A : Class) :
    (nb093AlphaDummy023 A) ≠ (nb093AlphaDummy030 A) := by
  unfold nb093AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0018 A) 0)

theorem nb093_alphaDummy_026_ne_031 (r d : Var) :
    (nb093AlphaDummy026 r d) ≠ (nb093AlphaDummy031 r d) := by
  unfold nb093AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0019 r d) 0)

theorem nb093_alphaDummy_023_ne_028 (A : Class) :
    (nb093AlphaDummy023 A) ≠ (nb093AlphaDummy028 A) := by
  unfold nb093AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0016 A) 0)

theorem nb093_alphaDummy_026_ne_029 (r d : Var) :
    (nb093AlphaDummy026 r d) ≠ (nb093AlphaDummy029 r d) := by
  unfold nb093AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0017 r d) 0)

theorem nb093_alphaDummy_024_ne_030 (A : Class) :
    (nb093AlphaDummy024 A) ≠ (nb093AlphaDummy030 A) := by
  unfold nb093AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0022 A) 0)

theorem nb093_alphaDummy_027_ne_031 (r d : Var) :
    (nb093AlphaDummy027 r d) ≠ (nb093AlphaDummy031 r d) := by
  unfold nb093AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0023 r d) 0)

theorem nb093_alphaDummy_024_ne_028 (A : Class) :
    (nb093AlphaDummy024 A) ≠ (nb093AlphaDummy028 A) := by
  unfold nb093AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0020 A) 0)

theorem nb093_alphaDummy_027_ne_029 (r d : Var) :
    (nb093AlphaDummy027 r d) ≠ (nb093AlphaDummy029 r d) := by
  unfold nb093AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0021 r d) 0)

theorem nb093_alphaDummy_023_ne_034 (A : Class) :
    (nb093AlphaDummy023 A) ≠ (nb093AlphaDummy034 A) := by
  unfold nb093AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0026 A) 0)

theorem nb093_alphaDummy_026_ne_035 (r d : Var) :
    (nb093AlphaDummy026 r d) ≠ (nb093AlphaDummy035 r d) := by
  unfold nb093AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0027 r d) 0)

theorem nb093_alphaDummy_023_ne_032 (A : Class) :
    (nb093AlphaDummy023 A) ≠ (nb093AlphaDummy032 A) := by
  unfold nb093AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0024 A) 0)

theorem nb093_alphaDummy_026_ne_033 (r d : Var) :
    (nb093AlphaDummy026 r d) ≠ (nb093AlphaDummy033 r d) := by
  unfold nb093AlphaDummy033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0025 r d) 0)

theorem nb093_alphaDummy_024_ne_036 (A : Class) :
    (nb093AlphaDummy024 A) ≠ (nb093AlphaDummy036 A) := by
  unfold nb093AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0030 A) 0)

theorem nb093_alphaDummy_027_ne_037 (r d : Var) :
    (nb093AlphaDummy027 r d) ≠ (nb093AlphaDummy037 r d) := by
  unfold nb093AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0031 r d) 0)

theorem nb093_alphaDummy_024_ne_032 (A : Class) :
    (nb093AlphaDummy024 A) ≠ (nb093AlphaDummy032 A) := by
  unfold nb093AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0028 A) 0)

theorem nb093_alphaDummy_027_ne_033 (r d : Var) :
    (nb093AlphaDummy027 r d) ≠ (nb093AlphaDummy033 r d) := by
  unfold nb093AlphaDummy033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0029 r d) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0000`. -/
@[expose]
noncomputable def nb093SplitAlpha0000 (A : Class) (r : Var) (d : Var) :
    TAlphaWff
      [((nb093AlphaDummy009 A), (nb093AlphaDummy011 r d)),
        ((nb093AlphaDummy008 A), (nb093AlphaDummy010 r d)),
        ((nb093AlphaDummy038 A), (nb093AlphaDummy039 r d)),
        ((nb093AlphaDummy012 A), (nb093AlphaDummy013 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy009 A))
          (Class.cv (nb093AlphaDummy000 A))) (Wff.neg
          (Wff.classEq (Class.cv (nb093AlphaDummy008 A))
            (synCun (synCphi (Class.cv (nb093AlphaDummy009 A))) (synCsn (synC0c))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy011 r d)) (Class.cv d)) (Wff.neg
          (Wff.classEq (Class.cv (nb093AlphaDummy010 r d))
            (synCun (synCphi (Class.cv (nb093AlphaDummy011 r d)))
              (synCsn (synC0c)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_009 A) (nb093_alphaDummy_d_ne_011 r d) <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_008 A) (nb093_alphaDummy_d_ne_010 r d) <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_038 A) (nb093_alphaDummy_d_ne_039 r d) <|
      TAlphaVar.there (nb093_alphaDummy_000_ne_012 A) (nb093_alphaDummy_d_ne_013 r d) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb093AlphaDummy001 A))).fv ∪ ((Class.cv (nb093AlphaDummy000
            A))).fv) (by decide))
        (freshVar_injective (((Class.cv r)).fv ∪ ((Class.cv d)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_009_ne_016 A) (nb093_alphaDummy_011_ne_018 r d) <|
          TAlphaVar.there (nb093_alphaDummy_009_ne_017 A) (nb093_alphaDummy_011_ne_019 r d) <|
          TAlphaVar.there (nb093_alphaDummy_009_ne_042 A) (nb093_alphaDummy_011_ne_043 r d) <|
          TAlphaVar.there (nb093_alphaDummy_009_ne_040 A) (nb093_alphaDummy_011_ne_041 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb093AlphaDummy009 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb093AlphaDummy011 r d))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_016_ne_023 A)
                    (nb093_alphaDummy_018_ne_026 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_016_ne_022 A) (nb093_alphaDummy_018_ne_025 r d) <|
                  TAlphaVar.there (nb093_alphaDummy_016_ne_020 A)
                    (nb093_alphaDummy_018_ne_021 r d) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb093_alphaDummy_023_ne_030 A)
                            (nb093_alphaDummy_026_ne_031 r d) <| TAlphaVar.there
                            (nb093_alphaDummy_023_ne_028 A) (nb093_alphaDummy_026_ne_029 r d) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb093_alphaDummy_024_ne_030 A)
                        (nb093_alphaDummy_027_ne_031 r d) <| TAlphaVar.there
                        (nb093_alphaDummy_024_ne_028 A) (nb093_alphaDummy_027_ne_029 r d) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_023_ne_034 A)
                    (nb093_alphaDummy_026_ne_035 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_023_ne_032 A) (nb093_alphaDummy_026_ne_033 r d) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_024_ne_036 A) (nb093_alphaDummy_027_ne_037 r d) <|
              TAlphaVar.there (nb093_alphaDummy_024_ne_032 A) (nb093_alphaDummy_027_ne_033 r d) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_016_ne_020 A) (nb093_alphaDummy_018_ne_021 r d) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_016_ne_020 A) (nb093_alphaDummy_018_ne_021 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_016_ne_020 A) (nb093_alphaDummy_018_ne_021 r d) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])

theorem nb093_alphaDummy_001_ne_009 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy009 A) := by
  unfold nb093AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0004 A) 1)

theorem nb093_alphaDummy_r_ne_011 (r d : Var) : r ≠ (nb093AlphaDummy011 r d) := by
  unfold nb093AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0006 r d) 1)

theorem nb093_alphaDummy_001_ne_008 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy008 A) := by
  unfold nb093AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0004 A) 0)

theorem nb093_alphaDummy_r_ne_010 (r d : Var) : r ≠ (nb093AlphaDummy010 r d) := by
  unfold nb093AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0006 r d) 0)

theorem nb093_alphaDummy_001_ne_014 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy014 A) := by
  unfold nb093AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0008 A) 0)

theorem nb093_alphaDummy_r_ne_015 (r d : Var) : r ≠ (nb093AlphaDummy015 r d) := by
  unfold nb093AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0009 r d) 0)

theorem nb093_alphaDummy_001_ne_012 (A : Class) :
    (nb093AlphaDummy001 A) ≠ (nb093AlphaDummy012 A) := by
  unfold nb093AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0005 A) 0)

theorem nb093_alphaDummy_r_ne_013 (r d : Var) : r ≠ (nb093AlphaDummy013 r d) := by
  unfold nb093AlphaDummy013
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb093_support_mem_0007 r d) 0)

/-- Checked nominal proof certificate identified upstream as `nb093_split_alpha_0001`. -/
@[expose]
noncomputable def nb093SplitAlpha0001 (A : Class) (r : Var) (d : Var)
    (dv_d_r : d ≠ r) :
    TAlphaWff
      [((nb093AlphaDummy012 A), (nb093AlphaDummy013 r d)),
        ((nb093AlphaDummy000 A), d), ((nb093AlphaDummy001 A), r),
        ((nb093AlphaDummy006 A), (nb093AlphaDummy007 r d)),
        ((nb093AlphaDummy004 A), (nb093AlphaDummy005 A r d)),
        ((nb093AlphaDummy002 A), (nb093AlphaDummy003 A r d))]
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy012 A)) (synCcompl
            (Class.cab (nb093AlphaDummy008 A)
              (synWrex (nb093AlphaDummy009 A) (Class.cv (nb093AlphaDummy001 A))
                (Wff.classEq (Class.cv (nb093AlphaDummy008 A))
                  (synCphi (Class.cv (nb093AlphaDummy009 A)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy012 A)) (synCcompl
              (Class.cab (nb093AlphaDummy008 A)
                (synWrex (nb093AlphaDummy009 A) (Class.cv (nb093AlphaDummy000 A))
                  (Wff.classEq (Class.cv (nb093AlphaDummy008 A))
                    (synCun (synCphi (Class.cv (nb093AlphaDummy009 A)))
                      (synCsn (synC0c))))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb093AlphaDummy013 r d)) (synCcompl
            (Class.cab (nb093AlphaDummy010 r d)
              (synWrex (nb093AlphaDummy011 r d) (Class.cv r)
                (Wff.classEq (Class.cv (nb093AlphaDummy010 r d))
                  (synCphi (Class.cv (nb093AlphaDummy011 r d)))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb093AlphaDummy013 r d)) (synCcompl
              (Class.cab (nb093AlphaDummy010 r d)
                (synWrex (nb093AlphaDummy011 r d) (Class.cv d)
                  (Wff.classEq (Class.cv (nb093AlphaDummy010 r d))
                    (synCun (synCphi (Class.cv (nb093AlphaDummy011 r d)))
                      (synCsn (synC0c)))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_009 A) (nb093_alphaDummy_r_ne_011 r d) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_008 A) (nb093_alphaDummy_r_ne_010 r d) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_014 A) (nb093_alphaDummy_r_ne_015 r d) <|
          TAlphaVar.there (nb093_alphaDummy_001_ne_012 A) (nb093_alphaDummy_r_ne_013 r d) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_d_r) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb093AlphaDummy001 A))).fv ∪ ((Class.cv
                (nb093AlphaDummy000 A))).fv) (by decide))
            (freshVar_injective (((Class.cv r)).fv ∪ ((Class.cv d)).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_009_ne_016 A) (nb093_alphaDummy_011_ne_018 r d) <|
          TAlphaVar.there (nb093_alphaDummy_009_ne_017 A) (nb093_alphaDummy_011_ne_019 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb093AlphaDummy009 A))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb093AlphaDummy011 r d))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_016_ne_023 A)
                    (nb093_alphaDummy_018_ne_026 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_016_ne_022 A) (nb093_alphaDummy_018_ne_025 r d) <|
                  TAlphaVar.there (nb093_alphaDummy_016_ne_020 A)
                    (nb093_alphaDummy_018_ne_021 r d) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb093_alphaDummy_023_ne_030 A)
                            (nb093_alphaDummy_026_ne_031 r d) <| TAlphaVar.there
                            (nb093_alphaDummy_023_ne_028 A) (nb093_alphaDummy_026_ne_029 r d) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb093_alphaDummy_024_ne_030 A)
                        (nb093_alphaDummy_027_ne_031 r d) <| TAlphaVar.there
                        (nb093_alphaDummy_024_ne_028 A) (nb093_alphaDummy_027_ne_029 r d) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb093_alphaDummy_023_ne_034 A)
                    (nb093_alphaDummy_026_ne_035 r d) <| TAlphaVar.there
                    (nb093_alphaDummy_023_ne_032 A) (nb093_alphaDummy_026_ne_033 r d) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb093AlphaDummy016 A))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb093AlphaDummy018 r d))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_024_ne_036 A) (nb093_alphaDummy_027_ne_037 r d) <|
              TAlphaVar.there (nb093_alphaDummy_024_ne_032 A) (nb093_alphaDummy_027_ne_033 r d) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb093_alphaDummy_016_ne_020 A) (nb093_alphaDummy_018_ne_021 r d) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_016_ne_020 A) (nb093_alphaDummy_018_ne_021 r d) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb093_alphaDummy_016_ne_020 A) (nb093_alphaDummy_018_ne_021 r d) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab (TAlphaWff.ex (TAlphaWff.neg (nb093SplitAlpha0000 A r d)))


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
