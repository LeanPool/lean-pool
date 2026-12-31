/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001030Oddfin. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfOddfin`. -/


namespace OddfinAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 1)

/-- Bound variable `alphaDummy004` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy004 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy005 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy006 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy007 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy009 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy010` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy011` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy011 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv ∪
    ((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy013 : Var :=
  (freshVar (((Class.cv alphaDummy009)).fv ∪ ((Class.cv alphaDummy010)).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy014 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy009))).fv ∪ ((synCcompl (Class.cv alphaDummy010))).fv)
    0)

/-- Bound variable `alphaDummy015` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy015 : Var :=
  (freshVar (((Class.cv alphaDummy009)).fv ∪ ((Class.cv alphaDummy009)).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy010)).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy017 : Var :=
  (freshVar (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy019` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy019 : Var :=
  (freshVar (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy020` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy020 (n : Var) : Var :=
  (freshVar (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy021 (n : Var) : Var :=
  (freshVar (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy022` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy022 (n : Var) : Var :=
  (freshVar (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy023` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy023 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy024 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) 1)

/-- Bound variable `alphaDummy025` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy025 : Var :=
  (freshVar (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) 2)

/-- Bound variable `alphaDummy026` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy026 (n : Var) : Var :=
  (freshVar (((Class.cv n)).fv ∪ ((Class.cv n)).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy027 (n : Var) : Var :=
  (freshVar (((Class.cv n)).fv ∪ ((Class.cv n)).fv) 1)

/-- Bound variable `alphaDummy028` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy028 (n : Var) : Var :=
  (freshVar (((Class.cv n)).fv ∪ ((Class.cv n)).fv) 2)

/-- Bound variable `alphaDummy029` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy029 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv ∪
    ((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy030 (n : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv ∪
    ((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy031 : Var :=
  (freshVar (((Class.cv alphaDummy024)).fv ∪ ((Class.cv alphaDummy025)).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy032 (n : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy027 n))).fv ∪ ((Class.cv (alphaDummy028 n))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy033 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy024))).fv ∪ ((synCcompl (Class.cv alphaDummy025))).fv)
    0)

/-- Bound variable `alphaDummy034` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy034 (n : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy027 n)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy028 n)))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy035 : Var :=
  (freshVar (((Class.cv alphaDummy024)).fv ∪ ((Class.cv alphaDummy024)).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy036 (n : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy027 n))).fv ∪ ((Class.cv (alphaDummy027 n))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy037 : Var :=
  (freshVar (((Class.cv alphaDummy025)).fv ∪ ((Class.cv alphaDummy025)).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy038 (n : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy028 n))).fv ∪ ((Class.cv (alphaDummy028 n))).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy039 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv ∪
    ((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) 0)

/-- Bound variable `alphaDummy040` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy040 (n : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv ∪
    ((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv) 0)

/-- Bound variable `alphaDummy041` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy041 : Var :=
  (freshVar (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy019)).fv) 0)

/-- Bound variable `alphaDummy042` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy042 (n : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy021 n))).fv ∪ ((Class.cv (alphaDummy022 n))).fv) 0)

/-- Bound variable `alphaDummy043` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy043 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy018))).fv ∪ ((synCcompl (Class.cv alphaDummy019))).fv)
    0)

/-- Bound variable `alphaDummy044` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy044 (n : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy021 n)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy022 n)))).fv) 0)

/-- Bound variable `alphaDummy045` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy045 : Var :=
  (freshVar (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy018)).fv) 0)

/-- Bound variable `alphaDummy046` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy046 (n : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy021 n))).fv ∪ ((Class.cv (alphaDummy021 n))).fv) 0)

/-- Bound variable `alphaDummy047` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy047 : Var :=
  (freshVar (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy019)).fv) 0)

/-- Bound variable `alphaDummy048` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def alphaDummy048 (n : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy022 n))).fv ∪ ((Class.cv (alphaDummy022 n))).fv) 0)

theorem support_part_0000 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0000 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0000)

theorem support_part_0001 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0001 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  exact support_part_0001

theorem support_part_0002 :
    alphaDummy009 ∈ (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0002 :
    alphaDummy009 ∈ (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv ∪
      ((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv)
      support_part_0002)

theorem support_part_0003 : alphaDummy009 ∈ (((Class.cv alphaDummy009)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0003 :
    alphaDummy009 ∈ (((Class.cv alphaDummy009)).fv ∪ ((Class.cv alphaDummy010)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy010)).fv) support_part_0003)

theorem support_part_0004 :
    alphaDummy010 ∈ (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0004 :
    alphaDummy010 ∈ (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv ∪
      ((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy009) (Class.cv alphaDummy010))).fv)
      support_part_0004)

theorem support_part_0005 : alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0005 :
    alphaDummy010 ∈ (((Class.cv alphaDummy009)).fv ∪ ((Class.cv alphaDummy010)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy009)).fv) support_part_0005)

theorem support_part_0006 : alphaDummy009 ∈ (((synCcompl (Class.cv alphaDummy009))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0006 :
    alphaDummy009 ∈ (((synCcompl (Class.cv alphaDummy009))).fv ∪
      ((synCcompl (Class.cv alphaDummy010))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy010))).fv) support_part_0006)

theorem support_part_0007 : alphaDummy009 ∈ (((Class.cv alphaDummy009)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 :
    alphaDummy009 ∈ (((Class.cv alphaDummy009)).fv ∪ ((Class.cv alphaDummy009)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy009)).fv) support_part_0007)

theorem support_part_0008 : alphaDummy010 ∈ (((synCcompl (Class.cv alphaDummy010))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0008 :
    alphaDummy010 ∈ (((synCcompl (Class.cv alphaDummy009))).fv ∪
      ((synCcompl (Class.cv alphaDummy010))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy009))).fv) support_part_0008)

theorem support_part_0009 : alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0009 :
    alphaDummy010 ∈ (((Class.cv alphaDummy010)).fv ∪ ((Class.cv alphaDummy010)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy010)).fv) support_part_0009)

theorem support_part_0010 :
    alphaDummy000 ∈ (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cplc, eq_self,
    or_self]

theorem support_mem_0010 :
    alphaDummy000 ∈ (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪
      ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0010)

theorem support_part_0011 (n : Var) : n ∈ (((synCplc (Class.cv n) (Class.cv n))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cplc, eq_self,
    or_self]

theorem support_mem_0011 (n : Var) :
    n ∈ (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) (support_part_0011 n))

theorem support_part_0012 : alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0012 :
    alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy000)).fv) support_part_0012)

theorem support_part_0013 (n : Var) : n ∈ (((Class.cv n)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0013 (n : Var) : n ∈ (((Class.cv n)).fv ∪ ((Class.cv n)).fv) := by
  exact (Finset.mem_union_left (((Class.cv n)).fv) (support_part_0013 n))

theorem support_part_0014 :
    alphaDummy024 ∈ (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0014 :
    alphaDummy024 ∈ (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv ∪
      ((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv)
      support_part_0014)

theorem support_part_0015 (n : Var) :
    (alphaDummy027 n) ∈ (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0015 (n : Var) :
    (alphaDummy027 n) ∈ (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv ∪
      ((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv)
      (support_part_0015 n))

theorem support_part_0016 : alphaDummy024 ∈ (((Class.cv alphaDummy024)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0016 :
    alphaDummy024 ∈ (((Class.cv alphaDummy024)).fv ∪ ((Class.cv alphaDummy025)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy025)).fv) support_part_0016)

theorem support_part_0017 (n : Var) : (alphaDummy027 n) ∈ (((Class.cv (alphaDummy027 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0017 (n : Var) :
    (alphaDummy027 n) ∈ (((Class.cv (alphaDummy027 n))).fv ∪ ((Class.cv (alphaDummy028 n))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy028 n))).fv) (support_part_0017 n))

theorem support_part_0018 :
    alphaDummy025 ∈ (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0018 :
    alphaDummy025 ∈ (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv ∪
      ((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy024) (Class.cv alphaDummy025))).fv)
      support_part_0018)

theorem support_part_0019 (n : Var) :
    (alphaDummy028 n) ∈ (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0019 (n : Var) :
    (alphaDummy028 n) ∈ (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv ∪
      ((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))).fv)
      (support_part_0019 n))

theorem support_part_0020 : alphaDummy025 ∈ (((Class.cv alphaDummy025)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0020 :
    alphaDummy025 ∈ (((Class.cv alphaDummy024)).fv ∪ ((Class.cv alphaDummy025)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy024)).fv) support_part_0020)

theorem support_part_0021 (n : Var) : (alphaDummy028 n) ∈ (((Class.cv (alphaDummy028 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0021 (n : Var) :
    (alphaDummy028 n) ∈ (((Class.cv (alphaDummy027 n))).fv ∪ ((Class.cv (alphaDummy028 n))).fv) :=
  by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy027 n))).fv) (support_part_0021 n))

theorem support_part_0022 : alphaDummy024 ∈ (((synCcompl (Class.cv alphaDummy024))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0022 :
    alphaDummy024 ∈ (((synCcompl (Class.cv alphaDummy024))).fv ∪
      ((synCcompl (Class.cv alphaDummy025))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy025))).fv) support_part_0022)

theorem support_part_0023 (n : Var) :
    (alphaDummy027 n) ∈ (((synCcompl (Class.cv (alphaDummy027 n)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0023 (n : Var) :
    (alphaDummy027 n) ∈ (((synCcompl (Class.cv (alphaDummy027 n)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy028 n)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy028 n)))).fv) (support_part_0023 n))

theorem support_part_0024 : alphaDummy024 ∈ (((Class.cv alphaDummy024)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0024 :
    alphaDummy024 ∈ (((Class.cv alphaDummy024)).fv ∪ ((Class.cv alphaDummy024)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy024)).fv) support_part_0024)

theorem support_part_0025 (n : Var) : (alphaDummy027 n) ∈ (((Class.cv (alphaDummy027 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0025 (n : Var) :
    (alphaDummy027 n) ∈ (((Class.cv (alphaDummy027 n))).fv ∪ ((Class.cv (alphaDummy027 n))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy027 n))).fv) (support_part_0025 n))

theorem support_part_0026 : alphaDummy025 ∈ (((synCcompl (Class.cv alphaDummy025))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0026 :
    alphaDummy025 ∈ (((synCcompl (Class.cv alphaDummy024))).fv ∪
      ((synCcompl (Class.cv alphaDummy025))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy024))).fv) support_part_0026)

theorem support_part_0027 (n : Var) :
    (alphaDummy028 n) ∈ (((synCcompl (Class.cv (alphaDummy028 n)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0027 (n : Var) :
    (alphaDummy028 n) ∈ (((synCcompl (Class.cv (alphaDummy027 n)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy028 n)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy027 n)))).fv) (support_part_0027 n))

theorem support_part_0028 : alphaDummy025 ∈ (((Class.cv alphaDummy025)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0028 :
    alphaDummy025 ∈ (((Class.cv alphaDummy025)).fv ∪ ((Class.cv alphaDummy025)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy025)).fv) support_part_0028)

theorem support_part_0029 (n : Var) : (alphaDummy028 n) ∈ (((Class.cv (alphaDummy028 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0029 (n : Var) :
    (alphaDummy028 n) ∈ (((Class.cv (alphaDummy028 n))).fv ∪ ((Class.cv (alphaDummy028 n))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy028 n))).fv) (support_part_0029 n))

theorem support_part_0030 :
    alphaDummy018 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0030 :
    alphaDummy018 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv ∪
      ((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv)
      support_part_0030)

theorem support_part_0031 (n : Var) :
    (alphaDummy021 n) ∈ (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0031 (n : Var) :
    (alphaDummy021 n) ∈ (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv ∪
      ((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv)
      (support_part_0031 n))

theorem support_part_0032 : alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0032 :
    alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy019)).fv) support_part_0032)

theorem support_part_0033 (n : Var) : (alphaDummy021 n) ∈ (((Class.cv (alphaDummy021 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0033 (n : Var) :
    (alphaDummy021 n) ∈ (((Class.cv (alphaDummy021 n))).fv ∪ ((Class.cv (alphaDummy022 n))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy022 n))).fv) (support_part_0033 n))

theorem support_part_0034 :
    alphaDummy019 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0034 :
    alphaDummy019 ∈ (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv ∪
      ((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy018) (Class.cv alphaDummy019))).fv)
      support_part_0034)

theorem support_part_0035 (n : Var) :
    (alphaDummy022 n) ∈ (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv)
      := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0035 (n : Var) :
    (alphaDummy022 n) ∈ (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv ∪
      ((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))).fv)
      (support_part_0035 n))

theorem support_part_0036 : alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0036 :
    alphaDummy019 ∈ (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy018)).fv) support_part_0036)

theorem support_part_0037 (n : Var) : (alphaDummy022 n) ∈ (((Class.cv (alphaDummy022 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0037 (n : Var) :
    (alphaDummy022 n) ∈ (((Class.cv (alphaDummy021 n))).fv ∪ ((Class.cv (alphaDummy022 n))).fv) :=
  by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy021 n))).fv) (support_part_0037 n))

theorem support_part_0038 : alphaDummy018 ∈ (((synCcompl (Class.cv alphaDummy018))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0038 :
    alphaDummy018 ∈ (((synCcompl (Class.cv alphaDummy018))).fv ∪
      ((synCcompl (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy019))).fv) support_part_0038)

theorem support_part_0039 (n : Var) :
    (alphaDummy021 n) ∈ (((synCcompl (Class.cv (alphaDummy021 n)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0039 (n : Var) :
    (alphaDummy021 n) ∈ (((synCcompl (Class.cv (alphaDummy021 n)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy022 n)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy022 n)))).fv) (support_part_0039 n))

theorem support_part_0040 : alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0040 :
    alphaDummy018 ∈ (((Class.cv alphaDummy018)).fv ∪ ((Class.cv alphaDummy018)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy018)).fv) support_part_0040)

theorem support_part_0041 (n : Var) : (alphaDummy021 n) ∈ (((Class.cv (alphaDummy021 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0041 (n : Var) :
    (alphaDummy021 n) ∈ (((Class.cv (alphaDummy021 n))).fv ∪ ((Class.cv (alphaDummy021 n))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy021 n))).fv) (support_part_0041 n))

theorem support_part_0042 : alphaDummy019 ∈ (((synCcompl (Class.cv alphaDummy019))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0042 :
    alphaDummy019 ∈ (((synCcompl (Class.cv alphaDummy018))).fv ∪
      ((synCcompl (Class.cv alphaDummy019))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy018))).fv) support_part_0042)

theorem support_part_0043 (n : Var) :
    (alphaDummy022 n) ∈ (((synCcompl (Class.cv (alphaDummy022 n)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0043 (n : Var) :
    (alphaDummy022 n) ∈ (((synCcompl (Class.cv (alphaDummy021 n)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy022 n)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy021 n)))).fv) (support_part_0043 n))

theorem support_part_0044 : alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0044 :
    alphaDummy019 ∈ (((Class.cv alphaDummy019)).fv ∪ ((Class.cv alphaDummy019)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy019)).fv) support_part_0044)

theorem support_part_0045 (n : Var) : (alphaDummy022 n) ∈ (((Class.cv (alphaDummy022 n))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0045 (n : Var) :
    (alphaDummy022 n) ∈ (((Class.cv (alphaDummy022 n))).fv ∪ ((Class.cv (alphaDummy022 n))).fv) :=
  by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy022 n))).fv) (support_part_0045 n))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def splitAlpha0000 (x n : Var) :
    TAlphaWff [(alphaDummy010, alphaDummy010), (alphaDummy009, alphaDummy009),
      (alphaDummy008, alphaDummy008), (alphaDummy001, alphaDummy001),
      (alphaDummy000, alphaDummy000), (alphaDummy003, alphaDummy003),
      (alphaDummy002, alphaDummy002), (alphaDummy000, n), (alphaDummy001, x)]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy009) (Class.cv alphaDummy010)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy008) (synCun (Class.cv alphaDummy009)
      (Class.cv alphaDummy010))))) (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy009)
      (Class.cv alphaDummy010)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy008)
      (synCun (Class.cv alphaDummy009) (Class.cv alphaDummy010))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0003 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0005 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0007 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0009 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def splitAlpha0001 (x n : Var) :
    TAlphaWff [(alphaDummy025, (alphaDummy028 n)), (alphaDummy024, (alphaDummy027 n)),
      (alphaDummy023, (alphaDummy026 n)), (alphaDummy018, (alphaDummy021 n)),
      (alphaDummy017, (alphaDummy020 n)), (alphaDummy000, n), (alphaDummy001, x)]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy024) (Class.cv alphaDummy025)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy023) (synCun (Class.cv alphaDummy024)
      (Class.cv alphaDummy025))))) (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy027 n))
      (Class.cv (alphaDummy028 n))) (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy026 n))
      (synCun (Class.cv (alphaDummy027 n)) (Class.cv (alphaDummy028 n)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0016 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 n) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 n) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv)
                    (by decide))
                (freshVar_injective (((Class.cv n)).fv ∪ ((Class.cv n)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0020 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 n) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0018 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 n) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) (by
            decide))
        (freshVar_injective (((Class.cv n)).fv ∪ ((Class.cv n)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) (by
            decide))
        (freshVar_injective (((Class.cv n)).fv ∪ ((Class.cv n)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 n) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 n) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy000)).fv ∪ ((Class.cv alphaDummy000)).fv) (by
            decide))
        (freshVar_injective (((Class.cv n)).fv ∪ ((Class.cv n)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 n) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def splitAlpha0002 (x n : Var) :
    TAlphaWff [(alphaDummy019, (alphaDummy022 n)), (alphaDummy018, (alphaDummy021 n)),
      (alphaDummy017, (alphaDummy020 n)), (alphaDummy000, n), (alphaDummy001, x)]
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy018) (Class.cv alphaDummy019)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy017) (synCun (Class.cv alphaDummy018)
      (Class.cv alphaDummy019))))) (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy021 n))
      (Class.cv (alphaDummy022 n))) (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy020 n))
      (synCun (Class.cv (alphaDummy021 n)) (Class.cv (alphaDummy022 n)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 n) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 n) 0)) <| TAlphaVar.there
                (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv
                    alphaDummy000))).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) (by
                    decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0036 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 n) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0034 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 n) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <| TAlphaVar.there
        (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪
            ((synC1c)).fv) (by decide))
        (freshVar_injective (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.there
        (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪
            ((synC1c)).fv) (by decide))
        (freshVar_injective (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0040 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 n) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0038 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 n) 0)) <| TAlphaVar.there
        (freshVar_injective (((synCplc (Class.cv alphaDummy000) (Class.cv alphaDummy000))).fv ∪
            ((synC1c)).fv) (by decide))
        (freshVar_injective (((synCplc (Class.cv n) (Class.cv n))).fv ∪ ((synC1c)).fv) (by
            decide)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0044 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0045 n) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0042 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0043 n) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0003` used by `nominalDfOddfin`. -/
@[expose]
noncomputable def splitAlpha0003 (x n : Var) (dv_n_x : n ≠ x) :
    TAlphaWff [(alphaDummy000, n), (alphaDummy001, x)]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy000) (synCnnc))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy001) (synCplc (synCplc (Class.cv alphaDummy000)
      (Class.cv alphaDummy000)) (synC1c))))) (Wff.imp (Wff.classMem (Class.cv n) (synCnnc))
      (Wff.neg (Wff.classEq (Class.cv x) (synCplc (synCplc (Class.cv n) (Class.cv n)) (synC1c)))))
      :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.all <| TAlphaWff.imp
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.conj
            (TAlphaWff.classMem
                (TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conj
                    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
                      TAlphaClass.cab <| TAlphaWff.objEq (TAlphaVar.here _ _ _) <|
                      TAlphaVar.here _ _ _) <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.neg <| TAlphaWff.conjSelf <|
                  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
              TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaWff.all <| TAlphaWff.imp
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
                (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
          TAlphaWff.classMem
            (TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 1)) <| TAlphaVar.there
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective ((∅ : Finset Var)) (by decide))
                        (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                      TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.neg (splitAlpha0000 x n)) <| TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.objMem
        (TAlphaVar.there
            (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
                alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem
                (synCplc (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by
                decide))
            (freshVar_injective (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv
                alphaDummy000)) (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem
                (synCplc (Class.cv alphaDummy001) (synC1c)) (Class.cv alphaDummy000)))))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classEq
    (TAlphaClass.cv <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_n_x) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 n) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 n) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 n) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 n) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.ex <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 2))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 n) 2)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 n) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 n) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 1))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 n) 1)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 n) 0)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.neg (splitAlpha0001 x n)) <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.ex <| TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide))
            (freshVar_injective ((∅ : Finset Var)) (by decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0001 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg (splitAlpha0002 x n)

end OddfinAlpha

open OddfinAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_oddfin`. -/
@[expose]
noncomputable def nominalDfOddfin (x : Var) (n : Var) (dv_n_x : n ≠ x) :
    Nominal.NPrf
      (.classEq (synCoddfin) (.cab x (synWa (synWrex n (synCnnc)
              (.classEq (.cv x) (synCplc (synCplc (.cv n) (.cv n)) (synC1c))))
            (synWne (.cv x) (synC0))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <|
    TAlphaWff.conj (TAlphaWff.ex (TAlphaWff.neg (splitAlpha0003 x n dv_n_x))) <| TAlphaWff.neg <|
    TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
    TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
    TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
      (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
    TAlphaWff.neg <| TAlphaWff.conjSelf <|
    TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
    TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
