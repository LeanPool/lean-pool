/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NAR5H088P001Part004

/-! NF weak partition development: NAR5H088P001Part005. -/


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

theorem nb088_alphaDummy_001_ne_003 (A B C R : Class) :
    (nb088AlphaDummy001 A B C R) ≠ (nb088AlphaDummy003 A B C R) := by
  unfold nb088AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0002 A B C R) 0)

theorem nb088_alphaDummy_002_ne_004 (u : Var) (A B C R : Class) :
    (nb088AlphaDummy002 u A B C R) ≠ (nb088AlphaDummy004 u A B C R) := by
  unfold nb088AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0003 u A B C R) 0)

theorem nb088_alphaDummy_000_ne_003 (A B C R : Class) :
    (nb088AlphaDummy000 A B C R) ≠ (nb088AlphaDummy003 A B C R) := by
  unfold nb088AlphaDummy003
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0000 A B C R) 0)

theorem nb088_alphaDummy_u_ne_004 (u : Var) (A B C R : Class) :
    u ≠ (nb088AlphaDummy004 u A B C R) := by
  unfold nb088AlphaDummy004
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0001 u A B C R) 0)

theorem nb088_alphaDummy_000_ne_006 (A B C R : Class) :
    (nb088AlphaDummy000 A B C R) ≠ (nb088AlphaDummy006 A B C R) := by
  unfold nb088AlphaDummy006
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0006 A B C R) 1)

theorem nb088_alphaDummy_u_ne_008 (u : Var) (A B C R : Class) :
    u ≠ (nb088AlphaDummy008 u A B C R) := by
  unfold nb088AlphaDummy008
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0008 u A B C R) 1)

theorem nb088_alphaDummy_000_ne_005 (A B C R : Class) :
    (nb088AlphaDummy000 A B C R) ≠ (nb088AlphaDummy005 A B C R) := by
  unfold nb088AlphaDummy005
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0006 A B C R) 0)

theorem nb088_alphaDummy_u_ne_007 (u : Var) (A B C R : Class) :
    u ≠ (nb088AlphaDummy007 u A B C R) := by
  unfold nb088AlphaDummy007
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0008 u A B C R) 0)

theorem nb088_alphaDummy_000_ne_011 (A B C R : Class) :
    (nb088AlphaDummy000 A B C R) ≠ (nb088AlphaDummy011 A B C R) := by
  unfold nb088AlphaDummy011
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0010 A B C R) 0)

theorem nb088_alphaDummy_u_ne_012 (u : Var) (A B C R : Class) :
    u ≠ (nb088AlphaDummy012 u A B C R) := by
  unfold nb088AlphaDummy012
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0011 u A B C R) 0)

theorem nb088_alphaDummy_000_ne_009 (A B C R : Class) :
    (nb088AlphaDummy000 A B C R) ≠ (nb088AlphaDummy009 A B C R) := by
  unfold nb088AlphaDummy009
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0007 A B C R) 0)

theorem nb088_alphaDummy_u_ne_010 (u : Var) (A B C R : Class) :
    u ≠ (nb088AlphaDummy010 u A B C R) := by
  unfold nb088AlphaDummy010
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0009 u A B C R) 0)

theorem nb088_alphaDummy_000_ne_001 (A B C R : Class) :
    (nb088AlphaDummy000 A B C R) ≠ (nb088AlphaDummy001 A B C R) := by
  unfold nb088AlphaDummy001
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0004 A B C R) 0)

theorem nb088_alphaDummy_u_ne_002 (u : Var) (A B C R : Class) :
    u ≠ (nb088AlphaDummy002 u A B C R) := by
  unfold nb088AlphaDummy002
  with_reducible exact Nat.ne_of_lt (mem_lt_freshVar (nb088_support_mem_0005 u A B C R) 0)

/-- Checked nominal proof certificate identified upstream as `nb088_split_alpha_0002`. -/
@[expose]
noncomputable def nb088SplitAlpha0002 (u : Var) (A : Class) (B : Class) (C : Class)
    (R : Class) :
    TAlphaWff
      [((nb088AlphaDummy001 A B C R), (nb088AlphaDummy002 u A B C R)),
        ((nb088AlphaDummy000 A B C R), u),
        ((nb088AlphaDummy003 A B C R), (nb088AlphaDummy004 u A B C R))]
      (Wff.classEq (Class.cv (nb088AlphaDummy003 A B C R))
        (synCop (Class.cv (nb088AlphaDummy000 A B C R))
          (Class.cv (nb088AlphaDummy001 A B C R))))
      (Wff.classEq (Class.cv (nb088AlphaDummy004 u A B C R))
        (synCop (Class.cv u) (Class.cv (nb088AlphaDummy002 u A B C R)))) :=
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there (Ne.symm (nb088_alphaDummy_001_ne_003 A B C R))
        (Ne.symm (nb088_alphaDummy_002_ne_004 u A B C R)) <| TAlphaVar.there
        (Ne.symm (nb088_alphaDummy_000_ne_003 A B C R))
        (Ne.symm (nb088_alphaDummy_u_ne_004 u A B C R)) <| TAlphaVar.here _ _ _) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb088_alphaDummy_000_ne_006 A B C R)
            (nb088_alphaDummy_u_ne_008 u A B C R) <| TAlphaVar.there
            (nb088_alphaDummy_000_ne_005 A B C R) (nb088_alphaDummy_u_ne_007 u A B C R) <|
          TAlphaVar.there (nb088_alphaDummy_000_ne_011 A B C R)
            (nb088_alphaDummy_u_ne_012 u A B C R) <| TAlphaVar.there
            (nb088_alphaDummy_000_ne_009 A B C R) (nb088_alphaDummy_u_ne_010 u A B C R) <|
          TAlphaVar.there (nb088_alphaDummy_000_ne_001 A B C R)
            (nb088_alphaDummy_u_ne_002 u A B C R) <| TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb088AlphaDummy000 A B C R))).fv ∪ ((Class.cv
                (nb088AlphaDummy001 A B C R))).fv) (by decide))
            (freshVar_injective (((Class.cv u)).fv ∪ ((Class.cv (nb088AlphaDummy002 u A B C R))).fv)
                (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb088_alphaDummy_006_ne_013 A B C R)
            (nb088_alphaDummy_008_ne_015 u A B C R) <| TAlphaVar.there
            (nb088_alphaDummy_006_ne_014 A B C R) (nb088_alphaDummy_008_ne_016 u A B C R) <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((Class.cv (nb088AlphaDummy006 A B C R))).fv) (by decide))
            (freshVar_injective (((Class.cv (nb088AlphaDummy008 u A B C R))).fv) (by decide)) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.imp
        (TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb088_alphaDummy_013_ne_020 A B C R)
                    (nb088_alphaDummy_015_ne_023 u A B C R) <| TAlphaVar.there
                    (nb088_alphaDummy_013_ne_019 A B C R) (nb088_alphaDummy_015_ne_022 u A B C R) <|
                  TAlphaVar.there (nb088_alphaDummy_013_ne_017 A B C R)
                    (nb088_alphaDummy_015_ne_018 u A B C R) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.reflOfClosed _ (synC1c) (by simp only [fv_syn_c1c])) <| TAlphaWff.conj
                (TAlphaWff.classEq
                    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
                        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                          TAlphaClass.cv <| TAlphaVar.there (nb088_alphaDummy_020_ne_027 A B C R)
                            (nb088_alphaDummy_023_ne_028 u A B C R) <| TAlphaVar.there
                            (nb088_alphaDummy_020_ne_025 A B C R)
                            (nb088_alphaDummy_023_ne_026 u A B C R) <| TAlphaVar.there
                            (freshVar_injective (((Class.cv (nb088AlphaDummy013 A B C R))).fv ∪
                                ((synC1c)).fv) (by decide))
                            (freshVar_injective (((Class.cv (nb088AlphaDummy015 u A B C R))).fv ∪
                                ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
                      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cv <| TAlphaVar.there (nb088_alphaDummy_021_ne_027 A B C R)
                        (nb088_alphaDummy_024_ne_028 u A B C R) <| TAlphaVar.there
                        (nb088_alphaDummy_021_ne_025 A B C R)
                        (nb088_alphaDummy_024_ne_026 u A B C R) <| TAlphaVar.here _ _ _) <|
                  TAlphaClass.reflOfClosed _ (synC0) (by simp only [fv_syn_c0])) <|
              TAlphaWff.classEq
                (TAlphaClass.cv <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb088AlphaDummy013 A B C R))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb088AlphaDummy015 u A B C R))).fv ∪
                        ((synC1c)).fv) (by decide)) <| TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb088AlphaDummy013 A B C R))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb088AlphaDummy015 u A B C R))).fv ∪
                        ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (nb088_alphaDummy_020_ne_031 A B C R)
                    (nb088_alphaDummy_023_ne_032 u A B C R) <| TAlphaVar.there
                    (nb088_alphaDummy_020_ne_029 A B C R) (nb088_alphaDummy_023_ne_030 u A B C R) <|
                  TAlphaVar.there
                    (freshVar_injective (((Class.cv (nb088AlphaDummy013 A B C R))).fv ∪
                        ((synC1c)).fv) (by decide))
                    (freshVar_injective (((Class.cv (nb088AlphaDummy015 u A B C R))).fv ∪
                        ((synC1c)).fv) (by decide)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
              TAlphaWff.neg <| TAlphaWff.conjSelf <|
              TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (nb088_alphaDummy_021_ne_033 A B C R)
                (nb088_alphaDummy_024_ne_034 u A B C R) <| TAlphaVar.there
                (nb088_alphaDummy_021_ne_029 A B C R) (nb088_alphaDummy_024_ne_030 u A B C R) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem
            (TAlphaClass.cv <| TAlphaVar.there (nb088_alphaDummy_013_ne_017 A B C R)
                (nb088_alphaDummy_015_ne_018 u A B C R) <| TAlphaVar.here _ _ _) <|
          TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (nb088_alphaDummy_013_ne_017 A B C R)
            (nb088_alphaDummy_015_ne_018 u A B C R) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
      TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there (nb088_alphaDummy_013_ne_017 A B C R)
            (nb088_alphaDummy_015_ne_018 u A B C R) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.reflOfClosed _ (synCnnc) (by simp only [fv_syn_cnnc])) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.neg (nb088SplitAlpha0001 u A B C R)

theorem nb088_focused_notmem_0000 (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy001 A B C R) ∉ C.fv :=
  by
  change
    freshVar
        (({(nb088AlphaDummy000 A B C R)} : Finset Var) ∪ ((synCpw1 (synCpw1 C))).fv ∪
          ((synCfdrowfib R A B (Class.cv (nb088AlphaDummy000 A B C R)))).fv)
        0 ∉
      C.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  right
  rw [fv_syn_cpw1 (synCpw1 C)]
  rw [fv_syn_cpw1 C]
  exact hu

theorem nb088_wpp_notmem_0106 (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy001 A B C R) ∉ ((synCpw1 (synCpw1 C))).fv := by
  simpa only [nb088AlphaDummy001, fv_syn_cpw1] using
    (nb088_focused_notmem_0000 A B C R)

theorem nb088_focused_notmem_0001 (u : Var) (A : Class) (B : Class) (C : Class)
    (R : Class) : (nb088AlphaDummy002 u A B C R) ∉ C.fv :=
  by
  change
    freshVar
        (({ u } : Finset Var) ∪ ((synCpw1 (synCpw1 C))).fv ∪
          ((synCfdrowfib R A B (Class.cv u))).fv)
        0 ∉
      C.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  left
  rw [Finset.mem_union]
  right
  rw [fv_syn_cpw1 (synCpw1 C)]
  rw [fv_syn_cpw1 C]
  exact hu

theorem nb088_wpp_notmem_0107 (u : Var) (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy002 u A B C R) ∉ ((synCpw1 (synCpw1 C))).fv := by
  simpa only [nb088AlphaDummy002, fv_syn_cpw1] using
    (nb088_focused_notmem_0001 u A B C R)

theorem nb088_focused_notmem_0002 (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy000 A B C R) ∉ C.fv :=
  by
  change freshVar ((R).fv ∪ (A).fv ∪ (B).fv ∪ (C).fv) 0 ∉ C.fv
  exact
    NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0
      (fun _ hu => Finset.mem_union_right _ (hu))

theorem nb088_wpp_notmem_0108 (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy000 A B C R) ∉ ((synCpw1 (synCpw1 C))).fv := by
  simpa only [nb088AlphaDummy000, fv_syn_cpw1] using
    (nb088_focused_notmem_0002 A B C R)

theorem nb088_wpp_notmem_0109 (u : Var) (C : Class) (dv_C_u : u ∉ C.fv) :
    u ∉ ((synCpw1 (synCpw1 C))).fv := by simpa only [fv_syn_cpw1] using dv_C_u

theorem nb088_focused_notmem_0003 (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy003 A B C R) ∉ C.fv :=
  by
  change
    freshVar
        (({(nb088AlphaDummy000 A B C R)} : Finset Var) ∪
            ({(nb088AlphaDummy001 A B C R)} : Finset Var) ∪ ((synWa
              (Wff.classMem (Class.cv (nb088AlphaDummy000 A B C R)) (synCpw1 (synCpw1 C)))
              (Wff.classEq (Class.cv (nb088AlphaDummy001 A B C R))
                (synCfdrowfib R A B (Class.cv (nb088AlphaDummy000 A B C R)))))).fv)
        0 ∉
      C.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  right
  rw [fv_syn_wa
      (Wff.classMem (Class.cv (nb088AlphaDummy000 A B C R)) (synCpw1 (synCpw1 C)))
      (Wff.classEq (Class.cv (nb088AlphaDummy001 A B C R))
        (synCfdrowfib R A B (Class.cv (nb088AlphaDummy000 A B C R))))]
  rw [Finset.mem_union]
  left
  rw [fv_wff_classMem (Class.cv (nb088AlphaDummy000 A B C R)) (synCpw1 (synCpw1 C))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cpw1 (synCpw1 C)]
  rw [fv_syn_cpw1 C]
  exact hu

theorem nb088_wpp_notmem_0110 (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy003 A B C R) ∉ ((synCpw1 (synCpw1 C))).fv := by
  simpa only [nb088AlphaDummy003, fv_syn_cpw1] using
    (nb088_focused_notmem_0003 A B C R)

theorem nb088_focused_notmem_0004 (u : Var) (A : Class) (B : Class) (C : Class)
    (R : Class) : (nb088AlphaDummy004 u A B C R) ∉ C.fv :=
  by
  change
    freshVar
        (({ u } : Finset Var) ∪ ({(nb088AlphaDummy002 u A B C R)} : Finset Var) ∪
          ((synWa (Wff.classMem (Class.cv u) (synCpw1 (synCpw1 C)))
              (Wff.classEq (Class.cv (nb088AlphaDummy002 u A B C R))
                (synCfdrowfib R A B (Class.cv u))))).fv)
        0 ∉
      C.fv
  refine NFChoice.DefinitionLeaves.AlphaFocusedSupport.freshVar_not_mem_of_subset 0 ?_
  intro supportVariable hu
  rw [Finset.mem_union]
  right
  rw [fv_syn_wa (Wff.classMem (Class.cv u) (synCpw1 (synCpw1 C)))
      (Wff.classEq (Class.cv (nb088AlphaDummy002 u A B C R))
        (synCfdrowfib R A B (Class.cv u)))]
  rw [Finset.mem_union]
  left
  rw [fv_wff_classMem (Class.cv u) (synCpw1 (synCpw1 C))]
  rw [Finset.mem_union]
  right
  rw [fv_syn_cpw1 (synCpw1 C)]
  rw [fv_syn_cpw1 C]
  exact hu

theorem nb088_wpp_notmem_0111 (u : Var) (A : Class) (B : Class) (C : Class) (R : Class) :
    (nb088AlphaDummy004 u A B C R) ∉ ((synCpw1 (synCpw1 C))).fv := by
  simpa only [nb088AlphaDummy004, fv_syn_cpw1] using
    (nb088_focused_notmem_0004 u A B C R)

theorem nb088_compact_envfresh_0007 (u : Var) (A : Class) (B : Class) (C : Class)
    (R : Class) (dv_C_u : u ∉ C.fv) :
    TEnvFresh
      [((nb088AlphaDummy001 A B C R), (nb088AlphaDummy002 u A B C R)),
        ((nb088AlphaDummy000 A B C R), u),
        ((nb088AlphaDummy003 A B C R), (nb088AlphaDummy004 u A B C R))]
      ((synCpw1 (synCpw1 C))).fv :=
  by
  exact
    (TEnvFresh.consFresh (nb088AlphaDummy001 A B C R) (nb088AlphaDummy002 u A B C R)
      (nb088_wpp_notmem_0106 A B C R) (nb088_wpp_notmem_0107 u A B C R)
      (TEnvFresh.consFresh (nb088AlphaDummy000 A B C R) u
        (nb088_wpp_notmem_0108 A B C R) (nb088_wpp_notmem_0109 u C dv_C_u)
        (TEnvFresh.consFresh (nb088AlphaDummy003 A B C R)
          (nb088AlphaDummy004 u A B C R) (nb088_wpp_notmem_0110 A B C R)
          (nb088_wpp_notmem_0111 u A B C R) (TEnvFresh.nil ((synCpw1 (synCpw1 C))).fv))))

/-- Checked nominal proof certificate identified upstream as `nb088_wpp_refl_0007`. -/
@[expose]
noncomputable def nb088WppRefl0007 (u : Var) (A : Class) (B : Class) (C : Class)
    (R : Class) (dv_C_u : u ∉ C.fv) :
    TReflOn
      [((nb088AlphaDummy001 A B C R), (nb088AlphaDummy002 u A B C R)),
        ((nb088AlphaDummy000 A B C R), u),
        ((nb088AlphaDummy003 A B C R), (nb088AlphaDummy004 u A B C R))]
      ((synCpw1 (synCpw1 C))).fv :=
  TEnvFresh.reflOn (nb088_compact_envfresh_0007 u A B C R dv_C_u)


end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
