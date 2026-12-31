/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR4C074C001Part005

/-! NF weak partition development: NAR4C074C001Part006. -/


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

/-- Checked nominal proof certificate identified upstream as `nb074_split_alpha_0001`. -/
@[expose]
noncomputable def nb074SplitAlpha0001 (x : Var) :
    TAlphaWff
      [((nb074AlphaDummy035), (nb074AlphaDummy036 x)),
        ((nb074AlphaDummy009), (nb074AlphaDummy010 x)),
        ((nb074AlphaDummy001), (nb074AlphaDummy002 x)),
        ((nb074AlphaDummy000), x),
        ((nb074AlphaDummy003), (nb074AlphaDummy004 x))]
      (Wff.imp (Wff.classMem (Class.cv (nb074AlphaDummy035))
          (Class.cab (nb074AlphaDummy005)
            (synWrex (nb074AlphaDummy006) (Class.cv (nb074AlphaDummy001))
              (Wff.classEq (Class.cv (nb074AlphaDummy005))
                (synCun (synCphi (Class.cv (nb074AlphaDummy006))) (synCsn (synC0c)))))))
        (Wff.neg (Wff.classMem (Class.cv (nb074AlphaDummy035))
            (Class.cab (nb074AlphaDummy005)
              (synWrex (nb074AlphaDummy006) (Class.cv (nb074AlphaDummy001))
                (Wff.classEq (Class.cv (nb074AlphaDummy005))
                  (synCun (synCphi (Class.cv (nb074AlphaDummy006)))
                    (synCsn (synC0c)))))))))
      (Wff.imp (Wff.classMem (Class.cv (nb074AlphaDummy036 x))
          (Class.cab (nb074AlphaDummy007 x)
            (synWrex (nb074AlphaDummy008 x) (Class.cv (nb074AlphaDummy002 x))
              (Wff.classEq (Class.cv (nb074AlphaDummy007 x))
                (synCun (synCphi (Class.cv (nb074AlphaDummy008 x)))
                  (synCsn (synC0c))))))) (Wff.neg
          (Wff.classMem (Class.cv (nb074AlphaDummy036 x))
            (Class.cab (nb074AlphaDummy007 x)
              (synWrex (nb074AlphaDummy008 x) (Class.cv (nb074AlphaDummy002 x))
                (Wff.classEq (Class.cv (nb074AlphaDummy007 x))
                  (synCun (synCphi (Class.cv (nb074AlphaDummy008 x)))
                    (synCsn (synC0c))))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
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
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.conj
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
                      TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <|
                  TAlphaWff.conj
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
                          TAlphaClass.cv <| TAlphaVar.there nb074_alphaDummy_021_ne_027
                            (nb074_alphaDummy_024_ne_028 x) <| TAlphaVar.there
                            nb074_alphaDummy_021_ne_025 (nb074_alphaDummy_024_ne_026 x) <|
                          TAlphaVar.here _ _ _) <|
                      TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
                  TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <|
                      TAlphaVar.there nb074_alphaDummy_020_ne_031 (nb074_alphaDummy_023_ne_032 x) <|
                      TAlphaVar.there nb074_alphaDummy_020_ne_029 (nb074_alphaDummy_023_ne_030 x) <|
                      TAlphaVar.there
                        (freshVar_injective (((Class.cv (nb074AlphaDummy013))).fv ∪ ((synC1c)).fv)
                            (by decide))
                        (freshVar_injective (((Class.cv (nb074AlphaDummy015 x))).fv ∪ ((synC1c)).fv)
                            (by decide)) <| TAlphaVar.here _ _ _) <|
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
        (by simp only [fv_syn_ccompl, fv_syn_csn, fv_syn_c0c]))
    (nb074SplitAlpha0000 x)

theorem nb074_alphaDummy_001_ne_003 : nb074AlphaDummy001 ≠ nb074AlphaDummy003 := by
  unfold nb074AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0002 0)

theorem nb074_alphaDummy_002_ne_004 (x : Var) :
    (nb074AlphaDummy002 x) ≠ (nb074AlphaDummy004 x) := by
  unfold nb074AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0003 x) 0)

theorem nb074_alphaDummy_000_ne_003 : nb074AlphaDummy000 ≠ nb074AlphaDummy003 := by
  unfold nb074AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0000 0)

theorem nb074_alphaDummy_x_ne_004 (x : Var) : x ≠ (nb074AlphaDummy004 x) := by
  unfold nb074AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0001 x) 0)

theorem nb074_alphaDummy_000_ne_006 : nb074AlphaDummy000 ≠ nb074AlphaDummy006 := by
  unfold nb074AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0006 1)

theorem nb074_alphaDummy_x_ne_008 (x : Var) : x ≠ (nb074AlphaDummy008 x) := by
  unfold nb074AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0008 x) 1)

theorem nb074_alphaDummy_000_ne_005 : nb074AlphaDummy000 ≠ nb074AlphaDummy005 := by
  unfold nb074AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0006 0)

theorem nb074_alphaDummy_x_ne_007 (x : Var) : x ≠ (nb074AlphaDummy007 x) := by
  unfold nb074AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0008 x) 0)

theorem nb074_alphaDummy_000_ne_011 : nb074AlphaDummy000 ≠ nb074AlphaDummy011 := by
  unfold nb074AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0010 0)

theorem nb074_alphaDummy_x_ne_012 (x : Var) : x ≠ (nb074AlphaDummy012 x) := by
  unfold nb074AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0011 x) 0)

theorem nb074_alphaDummy_000_ne_009 : nb074AlphaDummy000 ≠ nb074AlphaDummy009 := by
  unfold nb074AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0007 0)

theorem nb074_alphaDummy_x_ne_010 (x : Var) : x ≠ (nb074AlphaDummy010 x) := by
  unfold nb074AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0009 x) 0)

theorem nb074_alphaDummy_000_ne_001 : nb074AlphaDummy000 ≠ nb074AlphaDummy001 := by
  unfold nb074AlphaDummy001
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar nb074_support_mem_0004 0)

theorem nb074_alphaDummy_x_ne_002 (x : Var) : x ≠ (nb074AlphaDummy002 x) := by
  unfold nb074AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb074_support_mem_0005 x) 0)

/-- Checked nominal proof certificate identified upstream as `nb074_split_alpha_0002`. -/
@[expose]
noncomputable def nb074SplitAlpha0002 (x : Var) :
    TAlphaWff
      [((nb074AlphaDummy001), (nb074AlphaDummy002 x)), ((nb074AlphaDummy000), x),
        ((nb074AlphaDummy003), (nb074AlphaDummy004 x))]
      (Wff.classEq (Class.cv (nb074AlphaDummy003))
        (synCop (Class.cv (nb074AlphaDummy000)) (Class.cv (nb074AlphaDummy001))))
      (Wff.classEq (Class.cv (nb074AlphaDummy004 x))
        (synCop (Class.cv x) (Class.cv (nb074AlphaDummy002 x)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (Ne.symm nb074_alphaDummy_001_ne_003)
        (Ne.symm (nb074_alphaDummy_002_ne_004 x)) <| TAlphaVar.there
        (Ne.symm nb074_alphaDummy_000_ne_003) (Ne.symm (nb074_alphaDummy_x_ne_004 x)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_000_ne_006 (nb074_alphaDummy_x_ne_008 x) <|
          TAlphaVar.there nb074_alphaDummy_000_ne_005 (nb074_alphaDummy_x_ne_007 x) <|
          TAlphaVar.there nb074_alphaDummy_000_ne_011 (nb074_alphaDummy_x_ne_012 x) <|
          TAlphaVar.there nb074_alphaDummy_000_ne_009 (nb074_alphaDummy_x_ne_010 x) <|
          TAlphaVar.there nb074_alphaDummy_000_ne_001 (nb074_alphaDummy_x_ne_002 x) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb074AlphaDummy000))).fv ∪ ((Class.cv
                (nb074AlphaDummy001))).fv) (by decide))
            (freshVar_injective (((Class.cv x)).fv ∪ ((Class.cv (nb074AlphaDummy002 x))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there nb074_alphaDummy_006_ne_013 (nb074_alphaDummy_008_ne_015 x) <|
          TAlphaVar.there nb074_alphaDummy_006_ne_014 (nb074_alphaDummy_008_ne_016 x) <|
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
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.neg (nb074SplitAlpha0001 x)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
