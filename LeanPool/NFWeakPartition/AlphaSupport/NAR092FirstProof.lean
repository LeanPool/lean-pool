/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4H5C092M3Part001

/-! NF weak partition development: NAR4H5C092M3Part002. -/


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

theorem nb092_alphaDummy_001_ne_007 (R : Class) :
    (nb092AlphaDummy001 R) ≠ (nb092AlphaDummy007 R) := by
  unfold nb092AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0032 R) 1)

theorem nb092_alphaDummy_b_ne_009 (a b : Var) : b ≠ (nb092AlphaDummy009 a b) := by
  unfold nb092AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0034 a b) 1)

theorem nb092_alphaDummy_001_ne_006 (R : Class) :
    (nb092AlphaDummy001 R) ≠ (nb092AlphaDummy006 R) := by
  unfold nb092AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0032 R) 0)

theorem nb092_alphaDummy_b_ne_008 (a b : Var) : b ≠ (nb092AlphaDummy008 a b) := by
  unfold nb092AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0034 a b) 0)

theorem nb092_alphaDummy_001_ne_036 (R : Class) :
    (nb092AlphaDummy001 R) ≠ (nb092AlphaDummy036 R) := by
  unfold nb092AlphaDummy036
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0036 R) 0)

theorem nb092_alphaDummy_b_ne_037 (a b : Var) : b ≠ (nb092AlphaDummy037 a b) := by
  unfold nb092AlphaDummy037
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0037 a b) 0)

theorem nb092_alphaDummy_001_ne_010 (R : Class) :
    (nb092AlphaDummy001 R) ≠ (nb092AlphaDummy010 R) := by
  unfold nb092AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0033 R) 0)

theorem nb092_alphaDummy_b_ne_011 (a b : Var) : b ≠ (nb092AlphaDummy011 a b) := by
  unfold nb092AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0035 a b) 0)

theorem nb092_alphaDummy_007_ne_014 (R : Class) :
    (nb092AlphaDummy007 R) ≠ (nb092AlphaDummy014 R) := by
  unfold nb092AlphaDummy014
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0010 R) 0)

theorem nb092_alphaDummy_009_ne_016 (a b : Var) :
    (nb092AlphaDummy009 a b) ≠ (nb092AlphaDummy016 a b) := by
  unfold nb092AlphaDummy016
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0011 a b) 0)

theorem nb092_alphaDummy_007_ne_015 (R : Class) :
    (nb092AlphaDummy007 R) ≠ (nb092AlphaDummy015 R) := by
  unfold nb092AlphaDummy015
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0010 R) 1)

theorem nb092_alphaDummy_009_ne_017 (a b : Var) :
    (nb092AlphaDummy009 a b) ≠ (nb092AlphaDummy017 a b) := by
  unfold nb092AlphaDummy017
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0011 a b) 1)

theorem nb092_alphaDummy_007_ne_040 (R : Class) :
    (nb092AlphaDummy007 R) ≠ (nb092AlphaDummy040 R) := by
  unfold nb092AlphaDummy040
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0040 R) 0)

theorem nb092_alphaDummy_009_ne_041 (a b : Var) :
    (nb092AlphaDummy009 a b) ≠ (nb092AlphaDummy041 a b) := by
  unfold nb092AlphaDummy041
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0041 a b) 0)

theorem nb092_alphaDummy_007_ne_038 (R : Class) :
    (nb092AlphaDummy007 R) ≠ (nb092AlphaDummy038 R) := by
  unfold nb092AlphaDummy038
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0038 R) 0)

theorem nb092_alphaDummy_009_ne_039 (a b : Var) :
    (nb092AlphaDummy009 a b) ≠ (nb092AlphaDummy039 a b) := by
  unfold nb092AlphaDummy039
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0039 a b) 0)

theorem nb092_alphaDummy_014_ne_021 (R : Class) :
    (nb092AlphaDummy014 R) ≠ (nb092AlphaDummy021 R) := by
  unfold nb092AlphaDummy021
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0014 R) 1)

theorem nb092_alphaDummy_016_ne_024 (a b : Var) :
    (nb092AlphaDummy016 a b) ≠ (nb092AlphaDummy024 a b) := by
  unfold nb092AlphaDummy024
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0015 a b) 1)

theorem nb092_alphaDummy_014_ne_020 (R : Class) :
    (nb092AlphaDummy014 R) ≠ (nb092AlphaDummy020 R) := by
  unfold nb092AlphaDummy020
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0014 R) 0)

theorem nb092_alphaDummy_016_ne_023 (a b : Var) :
    (nb092AlphaDummy016 a b) ≠ (nb092AlphaDummy023 a b) := by
  unfold nb092AlphaDummy023
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0015 a b) 0)

theorem nb092_alphaDummy_014_ne_018 (R : Class) :
    (nb092AlphaDummy014 R) ≠ (nb092AlphaDummy018 R) := by
  unfold nb092AlphaDummy018
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0012 R) 0)

theorem nb092_alphaDummy_016_ne_019 (a b : Var) :
    (nb092AlphaDummy016 a b) ≠ (nb092AlphaDummy019 a b) := by
  unfold nb092AlphaDummy019
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0013 a b) 0)

theorem nb092_alphaDummy_021_ne_028 (R : Class) :
    (nb092AlphaDummy021 R) ≠ (nb092AlphaDummy028 R) := by
  unfold nb092AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0018 R) 0)

theorem nb092_alphaDummy_024_ne_029 (a b : Var) :
    (nb092AlphaDummy024 a b) ≠ (nb092AlphaDummy029 a b) := by
  unfold nb092AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0019 a b) 0)

theorem nb092_alphaDummy_021_ne_026 (R : Class) :
    (nb092AlphaDummy021 R) ≠ (nb092AlphaDummy026 R) := by
  unfold nb092AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0016 R) 0)

theorem nb092_alphaDummy_024_ne_027 (a b : Var) :
    (nb092AlphaDummy024 a b) ≠ (nb092AlphaDummy027 a b) := by
  unfold nb092AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0017 a b) 0)

theorem nb092_alphaDummy_022_ne_028 (R : Class) :
    (nb092AlphaDummy022 R) ≠ (nb092AlphaDummy028 R) := by
  unfold nb092AlphaDummy028
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0022 R) 0)

theorem nb092_alphaDummy_025_ne_029 (a b : Var) :
    (nb092AlphaDummy025 a b) ≠ (nb092AlphaDummy029 a b) := by
  unfold nb092AlphaDummy029
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0023 a b) 0)

theorem nb092_alphaDummy_022_ne_026 (R : Class) :
    (nb092AlphaDummy022 R) ≠ (nb092AlphaDummy026 R) := by
  unfold nb092AlphaDummy026
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0020 R) 0)

theorem nb092_alphaDummy_025_ne_027 (a b : Var) :
    (nb092AlphaDummy025 a b) ≠ (nb092AlphaDummy027 a b) := by
  unfold nb092AlphaDummy027
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0021 a b) 0)

theorem nb092_alphaDummy_021_ne_032 (R : Class) :
    (nb092AlphaDummy021 R) ≠ (nb092AlphaDummy032 R) := by
  unfold nb092AlphaDummy032
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0026 R) 0)

theorem nb092_alphaDummy_024_ne_033 (a b : Var) :
    (nb092AlphaDummy024 a b) ≠ (nb092AlphaDummy033 a b) := by
  unfold nb092AlphaDummy033
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0027 a b) 0)

theorem nb092_alphaDummy_021_ne_030 (R : Class) :
    (nb092AlphaDummy021 R) ≠ (nb092AlphaDummy030 R) := by
  unfold nb092AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0024 R) 0)

theorem nb092_alphaDummy_024_ne_031 (a b : Var) :
    (nb092AlphaDummy024 a b) ≠ (nb092AlphaDummy031 a b) := by
  unfold nb092AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0025 a b) 0)

theorem nb092_alphaDummy_022_ne_034 (R : Class) :
    (nb092AlphaDummy022 R) ≠ (nb092AlphaDummy034 R) := by
  unfold nb092AlphaDummy034
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0030 R) 0)

theorem nb092_alphaDummy_025_ne_035 (a b : Var) :
    (nb092AlphaDummy025 a b) ≠ (nb092AlphaDummy035 a b) := by
  unfold nb092AlphaDummy035
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0031 a b) 0)

theorem nb092_alphaDummy_022_ne_030 (R : Class) :
    (nb092AlphaDummy022 R) ≠ (nb092AlphaDummy030 R) := by
  unfold nb092AlphaDummy030
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0028 R) 0)

theorem nb092_alphaDummy_025_ne_031 (a b : Var) :
    (nb092AlphaDummy025 a b) ≠ (nb092AlphaDummy031 a b) := by
  unfold nb092AlphaDummy031
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb092_support_mem_0029 a b) 0)

/-- Checked nominal proof certificate identified upstream as `nb092_split_alpha_0000`. -/
@[expose]
noncomputable def nb092SplitAlpha0000 (x : Var) (y : Var) (R : Class) (a : Var)
    (b : Var) :
    TAlphaWff
      [((nb092AlphaDummy036 R), (nb092AlphaDummy037 a b)),
        ((nb092AlphaDummy010 R), (nb092AlphaDummy011 a b)),
        ((nb092AlphaDummy001 R), b), ((nb092AlphaDummy000 R), a),
        ((nb092AlphaDummy004 R), (nb092AlphaDummy005 x y R a b))]
      (Wff.imp (Wff.classMem (Class.cv (nb092AlphaDummy036 R))
          (Class.cab (nb092AlphaDummy006 R)
            (synWrex (nb092AlphaDummy007 R) (Class.cv (nb092AlphaDummy001 R))
              (Wff.classEq (Class.cv (nb092AlphaDummy006 R))
                (synCun (synCphi (Class.cv (nb092AlphaDummy007 R)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb092AlphaDummy036 R))
            (Class.cab (nb092AlphaDummy006 R)
              (synWrex (nb092AlphaDummy007 R) (Class.cv (nb092AlphaDummy001 R))
                (Wff.classEq (Class.cv (nb092AlphaDummy006 R))
                  (synCun (synCphi (Class.cv (nb092AlphaDummy007 R)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb092AlphaDummy037 a b))
          (Class.cab (nb092AlphaDummy008 a b)
            (synWrex (nb092AlphaDummy009 a b) (Class.cv b)
              (Wff.classEq (Class.cv (nb092AlphaDummy008 a b))
                (synCun (synCphi (Class.cv (nb092AlphaDummy009 a b)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb092AlphaDummy037 a b))
            (Class.cab (nb092AlphaDummy008 a b)
              (synWrex (nb092AlphaDummy009 a b) (Class.cv b)
                (Wff.classEq (Class.cv (nb092AlphaDummy008 a b))
                  (synCun (synCphi (Class.cv (nb092AlphaDummy009 a b)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.impNegSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (nb092_alphaDummy_001_ne_007 R) (nb092_alphaDummy_b_ne_009 a b) <|
      TAlphaVar.there (nb092_alphaDummy_001_ne_006 R) (nb092_alphaDummy_b_ne_008 a b) <|
      TAlphaVar.there (nb092_alphaDummy_001_ne_036 R) (nb092_alphaDummy_b_ne_037 a b) <|
      TAlphaVar.there (nb092_alphaDummy_001_ne_010 R) (nb092_alphaDummy_b_ne_011 a b) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv (nb092AlphaDummy000 R))).fv ∪ ((Class.cv (nb092AlphaDummy001
            R))).fv) (by decide))
        (freshVar_injective (((Class.cv a)).fv ∪ ((Class.cv b)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb092_alphaDummy_007_ne_014 R) (nb092_alphaDummy_009_ne_016 a b) <|
          TAlphaVar.there (nb092_alphaDummy_007_ne_015 R) (nb092_alphaDummy_009_ne_017 a b) <|
          TAlphaVar.there (nb092_alphaDummy_007_ne_040 R) (nb092_alphaDummy_009_ne_041 a b) <|
          TAlphaVar.there (nb092_alphaDummy_007_ne_038 R) (nb092_alphaDummy_009_ne_039 a b) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb092AlphaDummy007 R))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb092AlphaDummy009 a b))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb092_alphaDummy_014_ne_021 R)
                    (nb092_alphaDummy_016_ne_024 a b) <| TAlphaVar.there
                    (nb092_alphaDummy_014_ne_020 R) (nb092_alphaDummy_016_ne_023 a b) <|
                  TAlphaVar.there (nb092_alphaDummy_014_ne_018 R)
                    (nb092_alphaDummy_016_ne_019 a b) <| TAlphaVar.here _ _ _) <| TAlphaWff.ex <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb092_alphaDummy_021_ne_028 R)
                            (nb092_alphaDummy_024_ne_029 a b) <| TAlphaVar.there
                            (nb092_alphaDummy_021_ne_026 R) (nb092_alphaDummy_024_ne_027 a b) <|
                          TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb092AlphaDummy014 R))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb092AlphaDummy016 a b))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb092_alphaDummy_022_ne_028 R)
                        (nb092_alphaDummy_025_ne_029 a b) <| TAlphaVar.there
                        (nb092_alphaDummy_022_ne_026 R) (nb092_alphaDummy_025_ne_027 a b) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb092AlphaDummy014 R))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb092AlphaDummy016 a b))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb092AlphaDummy014 R))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb092AlphaDummy016 a b))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
              TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb092_alphaDummy_021_ne_032 R)
                    (nb092_alphaDummy_024_ne_033 a b) <| TAlphaVar.there
                    (nb092_alphaDummy_021_ne_030 R) (nb092_alphaDummy_024_ne_031 a b) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb092AlphaDummy014 R))).fv ∪ ((synC1c)).fv) (by
                        decide))
                    (freshVar_injective (((Class.cv (nb092AlphaDummy016 a b))).fv ∪ ((synC1c)).fv)
                        (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb092_alphaDummy_022_ne_034 R) (nb092_alphaDummy_025_ne_035 a b) <|
              TAlphaVar.there (nb092_alphaDummy_022_ne_030 R) (nb092_alphaDummy_025_ne_031 a b) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <|
              TAlphaVar.there (nb092_alphaDummy_014_ne_018 R) (nb092_alphaDummy_016_ne_019 a b) <|
              TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb092_alphaDummy_014_ne_018 R) (nb092_alphaDummy_016_ne_019 a b) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.neg <| TAlphaWff.classMem
        (TAlphaClass.cv <|
          TAlphaVar.there (nb092_alphaDummy_014_ne_018 R) (nb092_alphaDummy_016_ne_019 a b) <|
          TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.reflOfClosed _ (synCcompl (synCsn (synC0c)))
    (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c])


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
