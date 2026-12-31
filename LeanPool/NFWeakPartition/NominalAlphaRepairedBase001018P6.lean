/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001018P6. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfP6`. -/


namespace P6Alpha

/-- Bound variable `alphaDummy000` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy000 (A : Class) : Var :=
  (freshVar ((A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy001 (A : Class) : Var :=
  (freshVar (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv ∪
    ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv) 0)

/-- Bound variable `alphaDummy002` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy002 (x : Var) (A : Class) : Var :=
  (freshVar (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv ∪
    ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv) 0)

/-- Bound variable `alphaDummy003` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy003 (A : Class) : Var :=
  (freshVar (((synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪ (A).fv) 0)

/-- Bound variable `alphaDummy004` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy004 (x : Var) (A : Class) : Var :=
  (freshVar (((synCxpk (synCvv) (synCsn (synCsn (Class.cv x))))).fv ∪ (A).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy005 (A : Class) : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy006 (A : Class) : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) 1)

/-- Bound variable `alphaDummy007` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy007 (A : Class) : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) 2)

/-- Bound variable `alphaDummy008` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy008 (x : Var) : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy009 (x : Var) : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) 1)

/-- Bound variable `alphaDummy010` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy010 (x : Var) : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) 2)

/-- Bound variable `alphaDummy011` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy011 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy006 A)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy012 (x : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy009 x)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy013 (A : Class) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy006 A))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy006 A))))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy014 (x : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy009 x))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy009 x))))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy015 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy006 A)))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy016 (x : Var) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy009 x)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy017 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy006 A))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy018 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy009 x))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy019 (A : Class) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A))))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy020 (x : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x))))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy021 (A : Class) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy022 (x : Var) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy023 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy006 A))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy007 A))))).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy024 (x : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy009 x))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy010 x))))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy025 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy006 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy006 A)))).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy026 (x : Var) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy009 x)))).fv ∪
    ((synCsn (Class.cv (alphaDummy009 x)))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy027 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy007 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy007 A)))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy028 (x : Var) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy010 x)))).fv ∪
    ((synCsn (Class.cv (alphaDummy010 x)))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy029 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy007 A))).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy030 (x : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy010 x))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy031 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy032 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy000 A)))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy033 (x : Var) : Var :=
  (freshVar (((synCsn (Class.cv x))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy034 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfP6`. -/
@[expose]
noncomputable def alphaDummy035 (x : Var) : Var :=
  (freshVar (((Class.cv x)).fv) 0)

theorem fresh_010 (A : Class) :
    (alphaDummy001 A) ∉ (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))
      A)).fv ∪ ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv)
      := by
  exact
    freshVar_not_mem
      (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv ∪
        ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv)
      0

theorem fresh_011 (x : Var) (A : Class) :
    (alphaDummy002 x A) ∉ (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv ∪
      ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv) := by
  exact
    freshVar_not_mem
      (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv ∪
        ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv)
      0

theorem fresh_038 (A : Class) :
    (alphaDummy003 A) ∉ (((synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪
      (A).fv) := by
  exact
    freshVar_not_mem
      (((synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪ (A).fv)
      0

theorem fresh_039 (x : Var) (A : Class) :
    (alphaDummy004 x A) ∉ (((synCxpk (synCvv) (synCsn (synCsn (Class.cv x))))).fv ∪ (A).fv) := by
  exact
    freshVar_not_mem
      (((synCxpk (synCvv) (synCsn (synCsn (Class.cv x))))).fv ∪ (A).fv) 0

theorem fresh_040 (A : Class) : (alphaDummy000 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 0

theorem support_part_0000 (A : Class) :
    (alphaDummy006 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy006 A)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 (A : Class) :
    (alphaDummy006 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy006 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))))).fv)
      := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))))).fv)
      (support_part_0000 A))

theorem support_part_0001 (x : Var) :
    (alphaDummy009 x) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy009 x)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (x : Var) :
    (alphaDummy009 x) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy009 x)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))))).fv)
      := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))))).fv)
      (support_part_0001 x))

theorem support_part_0002 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy006 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0002 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy006 A))))).fv ∪
      ((synCsn (synCsn (Class.cv (alphaDummy006 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv (alphaDummy006 A))))).fv)
      (support_part_0002 A))

theorem support_part_0003 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (synCsn (Class.cv (alphaDummy009 x))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0003 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (synCsn (Class.cv (alphaDummy009 x))))).fv ∪
      ((synCsn (synCsn (Class.cv (alphaDummy009 x))))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv (alphaDummy009 x))))).fv)
      (support_part_0003 x))

theorem support_part_0004 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (Class.cv (alphaDummy006 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0004 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (Class.cv (alphaDummy006 A)))).fv) := by
  exact (support_part_0004 A)

theorem support_part_0005 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (Class.cv (alphaDummy009 x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0005 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (Class.cv (alphaDummy009 x)))).fv) := by
  exact (support_part_0005 x)

theorem support_part_0006 (A : Class) : (alphaDummy006 A) ∈ (((Class.cv (alphaDummy006 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 (A : Class) : (alphaDummy006 A) ∈ (((Class.cv (alphaDummy006 A))).fv) := by
  exact (support_part_0006 A)

theorem support_part_0007 (x : Var) : (alphaDummy009 x) ∈ (((Class.cv (alphaDummy009 x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (x : Var) : (alphaDummy009 x) ∈ (((Class.cv (alphaDummy009 x))).fv) := by
  exact (support_part_0007 x)

theorem support_part_0008 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A))))).fv)
      (support_part_0008 A))

theorem support_part_0009 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x))))).fv)
      (support_part_0009 x))

theorem support_part_0010 (A : Class) :
    (alphaDummy006 A) ∈ (((synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 (A : Class) :
    (alphaDummy006 A) ∈ (((synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))).fv) :=
  by
  exact (support_part_0010 A)

theorem support_part_0011 (x : Var) :
    (alphaDummy009 x) ∈ (((synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (x : Var) :
    (alphaDummy009 x) ∈ (((synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))).fv) :=
  by
  exact (support_part_0011 x)

theorem support_part_0012 (A : Class) :
    (alphaDummy006 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy006 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 (A : Class) :
    (alphaDummy006 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy006 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy007 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy007 A))))).fv)
      (support_part_0012 A))

theorem support_part_0013 (x : Var) :
    (alphaDummy009 x) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy009 x))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (x : Var) :
    (alphaDummy009 x) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy009 x))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy010 x))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy010 x))))).fv)
      (support_part_0013 x))

theorem support_part_0014 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (Class.cv (alphaDummy006 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0014 (A : Class) :
    (alphaDummy006 A) ∈ (((synCsn (Class.cv (alphaDummy006 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy006 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy006 A)))).fv) (support_part_0014 A))

theorem support_part_0015 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (Class.cv (alphaDummy009 x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0015 (x : Var) :
    (alphaDummy009 x) ∈ (((synCsn (Class.cv (alphaDummy009 x)))).fv ∪
      ((synCsn (Class.cv (alphaDummy009 x)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy009 x)))).fv) (support_part_0015 x))

theorem support_part_0016 (A : Class) :
    (alphaDummy007 A) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 (A : Class) :
    (alphaDummy007 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy006 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))))).fv)
      := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy006 A)))))).fv)
      (support_part_0016 A))

theorem support_part_0017 (x : Var) :
    (alphaDummy010 x) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0017 (x : Var) :
    (alphaDummy010 x) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy009 x)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))))).fv)
      := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy009 x)))))).fv)
      (support_part_0017 x))

theorem support_part_0018 (A : Class) :
    (alphaDummy007 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 (A : Class) :
    (alphaDummy007 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A))))).fv)
      (support_part_0018 A))

theorem support_part_0019 (x : Var) :
    (alphaDummy010 x) ∈ (((synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (x : Var) :
    (alphaDummy010 x) ∈ (((synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x))))).fv)
      (support_part_0019 x))

theorem support_part_0020 (A : Class) :
    (alphaDummy007 A) ∈ (((synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 (A : Class) :
    (alphaDummy007 A) ∈ (((synCpr (Class.cv (alphaDummy006 A)) (Class.cv (alphaDummy007 A)))).fv) :=
  by
  exact (support_part_0020 A)

theorem support_part_0021 (x : Var) :
    (alphaDummy010 x) ∈ (((synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (x : Var) :
    (alphaDummy010 x) ∈ (((synCpr (Class.cv (alphaDummy009 x)) (Class.cv (alphaDummy010 x)))).fv) :=
  by
  exact (support_part_0021 x)

theorem support_part_0022 (A : Class) :
    (alphaDummy007 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy007 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 (A : Class) :
    (alphaDummy007 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy006 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy007 A))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy006 A))))).fv)
      (support_part_0022 A))

theorem support_part_0023 (x : Var) :
    (alphaDummy010 x) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy010 x))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (x : Var) :
    (alphaDummy010 x) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy009 x))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy010 x))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy009 x))))).fv)
      (support_part_0023 x))

theorem support_part_0024 (A : Class) :
    (alphaDummy007 A) ∈ (((synCsn (Class.cv (alphaDummy007 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 (A : Class) :
    (alphaDummy007 A) ∈ (((synCsn (Class.cv (alphaDummy007 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy007 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy007 A)))).fv) (support_part_0024 A))

theorem support_part_0025 (x : Var) :
    (alphaDummy010 x) ∈ (((synCsn (Class.cv (alphaDummy010 x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (x : Var) :
    (alphaDummy010 x) ∈ (((synCsn (Class.cv (alphaDummy010 x)))).fv ∪
      ((synCsn (Class.cv (alphaDummy010 x)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy010 x)))).fv) (support_part_0025 x))

theorem support_part_0026 (A : Class) : (alphaDummy007 A) ∈ (((Class.cv (alphaDummy007 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 (A : Class) : (alphaDummy007 A) ∈ (((Class.cv (alphaDummy007 A))).fv) := by
  exact (support_part_0026 A)

theorem support_part_0027 (x : Var) : (alphaDummy010 x) ∈ (((Class.cv (alphaDummy010 x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (x : Var) : (alphaDummy010 x) ∈ (((Class.cv (alphaDummy010 x))).fv) := by
  exact (support_part_0027 x)

theorem support_part_0028 (A : Class) :
    (alphaDummy000 A) ∈ (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))
      A)).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin,
    fv_syn_csn, fv_syn_cvv, fv_syn_cxpk, eq_self, true_or, or_true]

theorem support_mem_0028 (A : Class) :
    (alphaDummy000 A) ∈ (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))
      A)).fv ∪ ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv)
      := by
  exact
    (Finset.mem_union_left
      (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A))))) A)).fv)
      (support_part_0028 A))

theorem support_part_0029 (x : Var) (A : Class) :
    x ∈ (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin,
    fv_syn_csn, fv_syn_cvv, fv_syn_cxpk, eq_self, true_or, or_true]

theorem support_mem_0029 (x : Var) (A : Class) :
    x ∈ (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv ∪
      ((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (synCxpk (synCvv) (synCsn (synCsn (Class.cv x)))) A)).fv)
      (support_part_0029 x A))

theorem support_part_0030 (A : Class) :
    (alphaDummy000 A) ∈ (((synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_csn,
    fv_syn_cvv, fv_syn_cxpk, eq_self, or_true]

theorem support_mem_0030 (A : Class) :
    (alphaDummy000 A) ∈ (((synCxpk (synCvv) (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪
      (A).fv) := by
  exact (Finset.mem_union_left ((A).fv) (support_part_0030 A))

theorem support_part_0031 (x : Var) :
    x ∈ (((synCxpk (synCvv) (synCsn (synCsn (Class.cv x))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_csn,
    fv_syn_cvv, fv_syn_cxpk, eq_self, or_true]

theorem support_mem_0031 (x : Var) (A : Class) :
    x ∈ (((synCxpk (synCvv) (synCsn (synCsn (Class.cv x))))).fv ∪ (A).fv) := by
  exact (Finset.mem_union_left ((A).fv) (support_part_0031 x))

theorem support_part_0032 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0032 (A : Class) :
    (alphaDummy000 A) ∈ (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) := by
  exact (Finset.mem_union_right (((synCvv)).fv) (support_part_0032 A))

theorem support_part_0033 (x : Var) : x ∈ (((synCsn (synCsn (Class.cv x)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0033 (x : Var) : x ∈ (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) := by
  exact (Finset.mem_union_right (((synCvv)).fv) (support_part_0033 x))

theorem support_part_0034 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (Class.cv (alphaDummy000 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0034 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (Class.cv (alphaDummy000 A)))).fv) := by
  exact (support_part_0034 A)

theorem support_part_0035 (x : Var) : x ∈ (((synCsn (Class.cv x))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0035 (x : Var) : x ∈ (((synCsn (Class.cv x))).fv) := by
  exact (support_part_0035 x)

theorem support_part_0036 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0036 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) := by
  exact (support_part_0036 A)

theorem support_part_0037 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0037 (x : Var) : x ∈ (((Class.cv x)).fv) := by
  exact (support_part_0037 x)

/-- Alpha certificate `splitAlpha0000` used by `nominalDfP6`. -/
@[expose]
noncomputable def splitAlpha0000 (x : Var) (A : Class) :
    TAlphaWff [((alphaDummy023 A), (alphaDummy024 x)), ((alphaDummy021 A), (alphaDummy022 x)),
      ((alphaDummy019 A), (alphaDummy020 x)), ((alphaDummy011 A), (alphaDummy012 x)),
      ((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy006 A), (alphaDummy009 x)),
      ((alphaDummy005 A), (alphaDummy008 x)), ((alphaDummy003 A), (alphaDummy004 x A)),
      ((alphaDummy001 A), (alphaDummy002 x A)), ((alphaDummy000 A), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy023 A))
      (synCcompl (synCsn (Class.cv (alphaDummy006 A)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy023 A))
      (synCcompl (synCsn (Class.cv (alphaDummy007 A)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy024 x))
      (synCcompl (synCsn (Class.cv (alphaDummy009 x)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy024 x))
      (synCcompl (synCsn (Class.cv (alphaDummy010 x))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.there
        (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv)
            (by decide))
        (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfP6`. -/
@[expose]
noncomputable def splitAlpha0001 (x : Var) (A : Class) :
    TAlphaWff [((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy006 A), (alphaDummy009 x)),
      ((alphaDummy005 A), (alphaDummy008 x)), ((alphaDummy003 A), (alphaDummy004 x A)),
      ((alphaDummy001 A), (alphaDummy002 x A)), ((alphaDummy000 A), x)]
      (Wff.imp (Wff.classEq (Class.cv (alphaDummy005 A)) (synCopk (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A)))) (Wff.neg (synWa (Wff.classMem (Class.cv (alphaDummy006 A))
      (synCvv)) (Wff.classMem (Class.cv (alphaDummy007 A))
      (synCsn (synCsn (Class.cv (alphaDummy000 A))))))))
      (Wff.imp (Wff.classEq (Class.cv (alphaDummy008 x)) (synCopk (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x)))) (Wff.neg (synWa (Wff.classMem (Class.cv (alphaDummy009 x))
      (synCvv)) (Wff.classMem (Class.cv (alphaDummy010 x)) (synCsn (synCsn (Class.cv x))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x A))) <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0036 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 2))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x) 2)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 1))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x) 1)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 x A) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 x A) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfP6`. -/
@[expose]
noncomputable def splitAlpha0002 (x : Var) (A : Class) :
    TAlphaWff [((alphaDummy023 A), (alphaDummy024 x)), ((alphaDummy021 A), (alphaDummy022 x)),
      ((alphaDummy019 A), (alphaDummy020 x)), ((alphaDummy011 A), (alphaDummy012 x)),
      ((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy006 A), (alphaDummy009 x)),
      ((alphaDummy005 A), (alphaDummy008 x)), ((alphaDummy000 A), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy023 A))
      (synCcompl (synCsn (Class.cv (alphaDummy006 A)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy023 A))
      (synCcompl (synCsn (Class.cv (alphaDummy007 A)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy024 x))
      (synCcompl (synCsn (Class.cv (alphaDummy009 x)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy024 x))
      (synCcompl (synCsn (Class.cv (alphaDummy010 x))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 x) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.there
        (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv)
            (by decide))
        (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 x) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0003` used by `nominalDfP6`. -/
@[expose]
noncomputable def splitAlpha0003 (x : Var) (A : Class) :
    TAlphaWff [((alphaDummy007 A), (alphaDummy010 x)), ((alphaDummy006 A), (alphaDummy009 x)),
      ((alphaDummy005 A), (alphaDummy008 x)), ((alphaDummy000 A), x)]
      (Wff.imp (Wff.classEq (Class.cv (alphaDummy005 A)) (synCopk (Class.cv (alphaDummy006 A))
      (Class.cv (alphaDummy007 A)))) (Wff.neg (synWa (Wff.classMem (Class.cv (alphaDummy006 A))
      (synCvv)) (Wff.classMem (Class.cv (alphaDummy007 A))
      (synCsn (synCsn (Class.cv (alphaDummy000 A))))))))
      (Wff.imp (Wff.classEq (Class.cv (alphaDummy008 x)) (synCopk (Class.cv (alphaDummy009 x))
      (Class.cv (alphaDummy010 x)))) (Wff.neg (synWa (Wff.classMem (Class.cv (alphaDummy009 x))
      (synCvv)) (Wff.classMem (Class.cv (alphaDummy010 x)) (synCsn (synCsn (Class.cv x))))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <|
      TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 x) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 x) 0)) <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0002 x A))) <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem
        (TAlphaClass.cv <| TAlphaVar.there
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv (alphaDummy000
                A))))).fv) (by decide))
            (freshVar_injective (((synCvv)).fv ∪ ((synCsn (synCsn (Class.cv x)))).fv) (by
                decide)) <| TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
      TAlphaWff.objEq (TAlphaVar.here _ _ _) (TAlphaVar.here _ _ _)) <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0036 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 x) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 2))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x) 2)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 1))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x) 1)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 x) 0)) <| TAlphaVar.here _ _ _

end P6Alpha

open P6Alpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_p6`. -/
@[expose]
noncomputable def nominalDfP6 (x : Var) (A : Class) (dv_A_x : x ∉ A.fv) :
    Nominal.NPrf
      (.classEq (synCp6 A)
        (.cab x (synWss (synCxpk (synCvv) (synCsn (synCsn (.cv x)))) A))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.classEq
      (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.ex (TAlphaWff.ex (TAlphaWff.neg (splitAlpha0001 x A)))) <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.reflOfFvFresh _ _
          (by
            intro a b h _
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨freshVar_not_mem_of_subset Finset.subset_union_right _,
                freshVar_not_mem_of_subset Finset.subset_union_right _⟩
            · exact ⟨freshVar_not_mem_of_subset (by
                  rw [fv_syn_cnin]
                  exact Finset.subset_union_right.trans Finset.subset_union_right) _,
                freshVar_not_mem_of_subset (by
                  rw [fv_syn_cnin]
                  exact Finset.subset_union_right.trans Finset.subset_union_right) _⟩
            · exact ⟨freshVar_not_mem _ _, dv_A_x⟩)) <|
      TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.neg (splitAlpha0003 x A)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
