/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001016Ins3k. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfIns3k`. -/


namespace Ins3kAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy000 (A : Class) : Var :=
  (freshVar ((A).fv) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy001 (A : Class) : Var :=
  (freshVar ((A).fv) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy002 (A : Class) : Var :=
  (freshVar ((A).fv) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy003 (A : Class) : Var :=
  (freshVar ((A).fv) 3)

/-- Bound variable `alphaDummy004` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy004 (A : Class) : Var :=
  (freshVar ((A).fv) 4)

/-- Bound variable `alphaDummy005` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy005 (A : Class) : Var :=
  (freshVar ((A).fv) 5)

/-- Bound variable `alphaDummy006` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy006 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy004 A)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy007 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy008 (A : Class) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy004 A))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy004 A))))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy009 (y : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy010 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy004 A)))).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy011 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy012 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy004 A))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy013 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy014 (A : Class) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A))))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy015 (y z : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
    (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy016 (A : Class) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy017 (y z : Var) : Var :=
  (freshVar (((synCpr (Class.cv y) (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy018 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy004 A))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy005 A))))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy019 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy020 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy004 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy004 A)))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy021 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy022 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy005 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy005 A)))).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy023 (z : Var) : Var :=
  (freshVar (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy024 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy005 A))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy025 (z : Var) : Var :=
  (freshVar (((Class.cv z)).fv) 0)

/-- Bound variable `alphaDummy026` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy026 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy000 A)))).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy027 (t : Var) : Var :=
  (freshVar (((synCsn (Class.cv t))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy028 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy000 A))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy029 (t : Var) : Var :=
  (freshVar (((Class.cv t)).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy030 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))))).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy031 (v u : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv u))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv u) (Class.cv v))))).fv) 0)

/-- Bound variable `alphaDummy032` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy032 (A : Class) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy001 A))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy001 A))))).fv) 0)

/-- Bound variable `alphaDummy033` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy033 (u : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv u)))).fv ∪ ((synCsn (synCsn (Class.cv u)))).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy034 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy001 A)))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy035 (u : Var) : Var :=
  (freshVar (((synCsn (Class.cv u))).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy036 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy001 A))).fv) 0)

/-- Bound variable `alphaDummy037` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy037 (u : Var) : Var :=
  (freshVar (((Class.cv u)).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy038 (A : Class) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A))))).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy039 (v u : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv ∪ ((synCsn (synCpr (Class.cv u)
    (Class.cv v)))).fv) 0)

/-- Bound variable `alphaDummy040` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy040 (A : Class) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))).fv) 0)

/-- Bound variable `alphaDummy041` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy041 (v u : Var) : Var :=
  (freshVar (((synCpr (Class.cv u) (Class.cv v))).fv) 0)

/-- Bound variable `alphaDummy042` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy042 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy002 A))))).fv) 0)

/-- Bound variable `alphaDummy043` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy043 (v u : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv u)))).fv ∪ ((synCcompl (synCsn (Class.cv v)))).fv) 0)

/-- Bound variable `alphaDummy044` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy044 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy001 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy001 A)))).fv) 0)

/-- Bound variable `alphaDummy045` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy045 (u : Var) : Var :=
  (freshVar (((synCsn (Class.cv u))).fv ∪ ((synCsn (Class.cv u))).fv) 0)

/-- Bound variable `alphaDummy046` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy046 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy002 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy002 A)))).fv) 0)

/-- Bound variable `alphaDummy047` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy047 (v : Var) : Var :=
  (freshVar (((synCsn (Class.cv v))).fv ∪ ((synCsn (Class.cv v))).fv) 0)

/-- Bound variable `alphaDummy048` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy048 (A : Class) : Var :=
  (freshVar (((Class.cv (alphaDummy002 A))).fv) 0)

/-- Bound variable `alphaDummy049` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy049 (v : Var) : Var :=
  (freshVar (((Class.cv v)).fv) 0)

/-- Bound variable `alphaDummy050` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy050 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))))).fv) 0)

/-- Bound variable `alphaDummy051` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy051 (u t : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv t))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv t) (Class.cv u))))).fv) 0)

/-- Bound variable `alphaDummy052` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy052 (A : Class) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv ∪
    ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) 0)

/-- Bound variable `alphaDummy053` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy053 (t : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv t)))).fv ∪ ((synCsn (synCsn (Class.cv t)))).fv) 0)

/-- Bound variable `alphaDummy054` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy054 (A : Class) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A))))).fv ∪
    ((synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A))))).fv) 0)

/-- Bound variable `alphaDummy055` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy055 (u t : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv ∪ ((synCsn (synCpr (Class.cv t)
    (Class.cv u)))).fv) 0)

/-- Bound variable `alphaDummy056` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy056 (A : Class) : Var :=
  (freshVar (((synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))).fv) 0)

/-- Bound variable `alphaDummy057` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy057 (u t : Var) : Var :=
  (freshVar (((synCpr (Class.cv t) (Class.cv u))).fv) 0)

/-- Bound variable `alphaDummy058` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy058 (A : Class) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv (alphaDummy000 A))))).fv ∪
    ((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv) 0)

/-- Bound variable `alphaDummy059` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy059 (u t : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv t)))).fv ∪ ((synCcompl (synCsn (Class.cv u)))).fv) 0)

/-- Bound variable `alphaDummy060` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy060 (A : Class) : Var :=
  (freshVar (((synCsn (Class.cv (alphaDummy000 A)))).fv ∪
    ((synCsn (Class.cv (alphaDummy000 A)))).fv) 0)

/-- Bound variable `alphaDummy061` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def alphaDummy061 (t : Var) : Var :=
  (freshVar (((synCsn (Class.cv t))).fv ∪ ((synCsn (Class.cv t))).fv) 0)

theorem fresh_056 (A : Class) : (alphaDummy000 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 0

theorem fresh_057 (A : Class) : (alphaDummy001 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 1

theorem fresh_058 (A : Class) : (alphaDummy002 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 2

theorem fresh_059 (A : Class) : (alphaDummy003 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 3

theorem fresh_060 (A : Class) : (alphaDummy004 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 4

theorem fresh_061 (A : Class) : (alphaDummy005 A) ∉ ((A).fv) := by
  exact freshVar_not_mem ((A).fv) 5

theorem support_part_0000 (A : Class) :
    (alphaDummy004 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy004 A)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 (A : Class) :
    (alphaDummy004 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy004 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))))).fv)
      := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))))).fv)
      (support_part_0000 A))

theorem support_part_0001 (y : Var) : y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (y z : Var) :
    y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv z))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv)
      (support_part_0001 y))

theorem support_part_0002 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy004 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0002 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy004 A))))).fv ∪
      ((synCsn (synCsn (Class.cv (alphaDummy004 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv (alphaDummy004 A))))).fv)
      (support_part_0002 A))

theorem support_part_0003 (y : Var) : y ∈ (((synCsn (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0003 (y : Var) :
    y ∈ (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv y)))).fv) (support_part_0003 y))

theorem support_part_0004 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (Class.cv (alphaDummy004 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0004 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (Class.cv (alphaDummy004 A)))).fv) := by
  exact (support_part_0004 A)

theorem support_part_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  exact (support_part_0005 y)

theorem support_part_0006 (A : Class) : (alphaDummy004 A) ∈ (((Class.cv (alphaDummy004 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 (A : Class) : (alphaDummy004 A) ∈ (((Class.cv (alphaDummy004 A))).fv) := by
  exact (support_part_0006 A)

theorem support_part_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  exact (support_part_0007 y)

theorem support_part_0008 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A))))).fv)
      (support_part_0008 A))

theorem support_part_0009 (y z : Var) : y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (y z : Var) :
    y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0009 y z))

theorem support_part_0010 (A : Class) :
    (alphaDummy004 A) ∈ (((synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 (A : Class) :
    (alphaDummy004 A) ∈ (((synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))).fv) :=
  by
  exact (support_part_0010 A)

theorem support_part_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0011 y z)

theorem support_part_0012 (A : Class) :
    (alphaDummy004 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy004 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 (A : Class) :
    (alphaDummy004 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy004 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy005 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy005 A))))).fv)
      (support_part_0012 A))

theorem support_part_0013 (y : Var) : y ∈ (((synCcompl (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (y z : Var) :
    y ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv z)))).fv) (support_part_0013 y))

theorem support_part_0014 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (Class.cv (alphaDummy004 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0014 (A : Class) :
    (alphaDummy004 A) ∈ (((synCsn (Class.cv (alphaDummy004 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy004 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy004 A)))).fv) (support_part_0014 A))

theorem support_part_0015 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0015 (y : Var) :
    y ∈ (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv y))).fv) (support_part_0015 y))

theorem support_part_0016 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy004 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))))).fv)
      := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy004 A)))))).fv)
      (support_part_0016 A))

theorem support_part_0017 (y z : Var) :
    z ∈ (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0017 (y z : Var) :
    z ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv z))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv y))))).fv)
      (support_part_0017 y z))

theorem support_part_0018 (A : Class) :
    (alphaDummy005 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 (A : Class) :
    (alphaDummy005 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy004 A))
      (Class.cv (alphaDummy005 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A))))).fv)
      (support_part_0018 A))

theorem support_part_0019 (y z : Var) : z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (y z : Var) :
    z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0019 y z))

theorem support_part_0020 (A : Class) :
    (alphaDummy005 A) ∈ (((synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 (A : Class) :
    (alphaDummy005 A) ∈ (((synCpr (Class.cv (alphaDummy004 A)) (Class.cv (alphaDummy005 A)))).fv) :=
  by
  exact (support_part_0020 A)

theorem support_part_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0021 y z)

theorem support_part_0022 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy005 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 (A : Class) :
    (alphaDummy005 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy004 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy005 A))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy004 A))))).fv)
      (support_part_0022 A))

theorem support_part_0023 (z : Var) : z ∈ (((synCcompl (synCsn (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (y z : Var) :
    z ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv y)))).fv) (support_part_0023 z))

theorem support_part_0024 (A : Class) :
    (alphaDummy005 A) ∈ (((synCsn (Class.cv (alphaDummy005 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 (A : Class) :
    (alphaDummy005 A) ∈ (((synCsn (Class.cv (alphaDummy005 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy005 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy005 A)))).fv) (support_part_0024 A))

theorem support_part_0025 (z : Var) : z ∈ (((synCsn (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (z : Var) :
    z ∈ (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv z))).fv) (support_part_0025 z))

theorem support_part_0026 (A : Class) : (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 (A : Class) : (alphaDummy005 A) ∈ (((Class.cv (alphaDummy005 A))).fv) := by
  exact (support_part_0026 A)

theorem support_part_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  exact (support_part_0027 z)

theorem support_part_0028 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (Class.cv (alphaDummy000 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0028 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (Class.cv (alphaDummy000 A)))).fv) := by
  exact (support_part_0028 A)

theorem support_part_0029 (t : Var) : t ∈ (((synCsn (Class.cv t))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0029 (t : Var) : t ∈ (((synCsn (Class.cv t))).fv) := by
  exact (support_part_0029 t)

theorem support_part_0030 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0030 (A : Class) : (alphaDummy000 A) ∈ (((Class.cv (alphaDummy000 A))).fv) := by
  exact (support_part_0030 A)

theorem support_part_0031 (t : Var) : t ∈ (((Class.cv t)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0031 (t : Var) : t ∈ (((Class.cv t)).fv) := by
  exact (support_part_0031 t)

theorem support_part_0032 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0032 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))))).fv)
      := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))))).fv)
      (support_part_0032 A))

theorem support_part_0033 (u : Var) : u ∈ (((synCcompl (synCsn (synCsn (Class.cv u))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0033 (v u : Var) :
    u ∈ (((synCcompl (synCsn (synCsn (Class.cv u))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv u)
      (Class.cv v))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv u) (Class.cv v))))).fv)
      (support_part_0033 u))

theorem support_part_0034 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy001 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0034 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy001 A))))).fv ∪
      ((synCsn (synCsn (Class.cv (alphaDummy001 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv (alphaDummy001 A))))).fv)
      (support_part_0034 A))

theorem support_part_0035 (u : Var) : u ∈ (((synCsn (synCsn (Class.cv u)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0035 (u : Var) :
    u ∈ (((synCsn (synCsn (Class.cv u)))).fv ∪ ((synCsn (synCsn (Class.cv u)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv u)))).fv) (support_part_0035 u))

theorem support_part_0036 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (Class.cv (alphaDummy001 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0036 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (Class.cv (alphaDummy001 A)))).fv) := by
  exact (support_part_0036 A)

theorem support_part_0037 (u : Var) : u ∈ (((synCsn (Class.cv u))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0037 (u : Var) : u ∈ (((synCsn (Class.cv u))).fv) := by
  exact (support_part_0037 u)

theorem support_part_0038 (A : Class) : (alphaDummy001 A) ∈ (((Class.cv (alphaDummy001 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0038 (A : Class) : (alphaDummy001 A) ∈ (((Class.cv (alphaDummy001 A))).fv) := by
  exact (support_part_0038 A)

theorem support_part_0039 (u : Var) : u ∈ (((Class.cv u)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0039 (u : Var) : u ∈ (((Class.cv u)).fv) := by
  exact (support_part_0039 u)

theorem support_part_0040 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0040 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A))))).fv)
      (support_part_0040 A))

theorem support_part_0041 (v u : Var) : u ∈ (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0041 (v u : Var) :
    u ∈ (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv ∪ ((synCsn (synCpr (Class.cv u)
      (Class.cv v)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv)
      (support_part_0041 v u))

theorem support_part_0042 (A : Class) :
    (alphaDummy001 A) ∈ (((synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0042 (A : Class) :
    (alphaDummy001 A) ∈ (((synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))).fv) :=
  by
  exact (support_part_0042 A)

theorem support_part_0043 (v u : Var) : u ∈ (((synCpr (Class.cv u) (Class.cv v))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0043 (v u : Var) : u ∈ (((synCpr (Class.cv u) (Class.cv v))).fv) := by
  exact (support_part_0043 v u)

theorem support_part_0044 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0044 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy002 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy002 A))))).fv)
      (support_part_0044 A))

theorem support_part_0045 (u : Var) : u ∈ (((synCcompl (synCsn (Class.cv u)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0045 (v u : Var) :
    u ∈ (((synCcompl (synCsn (Class.cv u)))).fv ∪ ((synCcompl (synCsn (Class.cv v)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv v)))).fv) (support_part_0045 u))

theorem support_part_0046 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (Class.cv (alphaDummy001 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0046 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (Class.cv (alphaDummy001 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy001 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy001 A)))).fv) (support_part_0046 A))

theorem support_part_0047 (u : Var) : u ∈ (((synCsn (Class.cv u))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0047 (u : Var) :
    u ∈ (((synCsn (Class.cv u))).fv ∪ ((synCsn (Class.cv u))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv u))).fv) (support_part_0047 u))

theorem support_part_0048 (A : Class) :
    (alphaDummy002 A) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0048 (A : Class) :
    (alphaDummy002 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))))).fv)
      := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy001 A)))))).fv)
      (support_part_0048 A))

theorem support_part_0049 (v u : Var) :
    v ∈ (((synCcompl (synCsn (synCpr (Class.cv u) (Class.cv v))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0049 (v u : Var) :
    v ∈ (((synCcompl (synCsn (synCsn (Class.cv u))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv u)
      (Class.cv v))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv u))))).fv)
      (support_part_0049 v u))

theorem support_part_0050 (A : Class) :
    (alphaDummy002 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0050 (A : Class) :
    (alphaDummy002 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy001 A))
      (Class.cv (alphaDummy002 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A))))).fv)
      (support_part_0050 A))

theorem support_part_0051 (v u : Var) : v ∈ (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0051 (v u : Var) :
    v ∈ (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv ∪ ((synCsn (synCpr (Class.cv u)
      (Class.cv v)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv u) (Class.cv v)))).fv)
      (support_part_0051 v u))

theorem support_part_0052 (A : Class) :
    (alphaDummy002 A) ∈ (((synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0052 (A : Class) :
    (alphaDummy002 A) ∈ (((synCpr (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))).fv) :=
  by
  exact (support_part_0052 A)

theorem support_part_0053 (v u : Var) : v ∈ (((synCpr (Class.cv u) (Class.cv v))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0053 (v u : Var) : v ∈ (((synCpr (Class.cv u) (Class.cv v))).fv) := by
  exact (support_part_0053 v u)

theorem support_part_0054 (A : Class) :
    (alphaDummy002 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy002 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0054 (A : Class) :
    (alphaDummy002 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy002 A))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv)
      (support_part_0054 A))

theorem support_part_0055 (v : Var) : v ∈ (((synCcompl (synCsn (Class.cv v)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0055 (v u : Var) :
    v ∈ (((synCcompl (synCsn (Class.cv u)))).fv ∪ ((synCcompl (synCsn (Class.cv v)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv u)))).fv) (support_part_0055 v))

theorem support_part_0056 (A : Class) :
    (alphaDummy002 A) ∈ (((synCsn (Class.cv (alphaDummy002 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0056 (A : Class) :
    (alphaDummy002 A) ∈ (((synCsn (Class.cv (alphaDummy002 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy002 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy002 A)))).fv) (support_part_0056 A))

theorem support_part_0057 (v : Var) : v ∈ (((synCsn (Class.cv v))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0057 (v : Var) :
    v ∈ (((synCsn (Class.cv v))).fv ∪ ((synCsn (Class.cv v))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv v))).fv) (support_part_0057 v))

theorem support_part_0058 (A : Class) : (alphaDummy002 A) ∈ (((Class.cv (alphaDummy002 A))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0058 (A : Class) : (alphaDummy002 A) ∈ (((Class.cv (alphaDummy002 A))).fv) := by
  exact (support_part_0058 A)

theorem support_part_0059 (v : Var) : v ∈ (((Class.cv v)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0059 (v : Var) : v ∈ (((Class.cv v)).fv) := by
  exact (support_part_0059 v)

theorem support_part_0060 (A : Class) :
    (alphaDummy000 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0060 (A : Class) :
    (alphaDummy000 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))))).fv)
      := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))))).fv)
      (support_part_0060 A))

theorem support_part_0061 (t : Var) : t ∈ (((synCcompl (synCsn (synCsn (Class.cv t))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0061 (u t : Var) :
    t ∈ (((synCcompl (synCsn (synCsn (Class.cv t))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv t)
      (Class.cv u))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv t) (Class.cv u))))).fv)
      (support_part_0061 t))

theorem support_part_0062 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0062 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv ∪
      ((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv (alphaDummy000 A))))).fv)
      (support_part_0062 A))

theorem support_part_0063 (t : Var) : t ∈ (((synCsn (synCsn (Class.cv t)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0063 (t : Var) :
    t ∈ (((synCsn (synCsn (Class.cv t)))).fv ∪ ((synCsn (synCsn (Class.cv t)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv t)))).fv) (support_part_0063 t))

theorem support_part_0064 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0064 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A))))).fv)
      (support_part_0064 A))

theorem support_part_0065 (u t : Var) : t ∈ (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0065 (u t : Var) :
    t ∈ (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv ∪ ((synCsn (synCpr (Class.cv t)
      (Class.cv u)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv)
      (support_part_0065 u t))

theorem support_part_0066 (A : Class) :
    (alphaDummy000 A) ∈ (((synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0066 (A : Class) :
    (alphaDummy000 A) ∈ (((synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))).fv) :=
  by
  exact (support_part_0066 A)

theorem support_part_0067 (u t : Var) : t ∈ (((synCpr (Class.cv t) (Class.cv u))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0067 (u t : Var) : t ∈ (((synCpr (Class.cv t) (Class.cv u))).fv) := by
  exact (support_part_0067 u t)

theorem support_part_0068 (A : Class) :
    (alphaDummy000 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy000 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0068 (A : Class) :
    (alphaDummy000 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy000 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv)
      (support_part_0068 A))

theorem support_part_0069 (t : Var) : t ∈ (((synCcompl (synCsn (Class.cv t)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0069 (u t : Var) :
    t ∈ (((synCcompl (synCsn (Class.cv t)))).fv ∪ ((synCcompl (synCsn (Class.cv u)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv u)))).fv) (support_part_0069 t))

theorem support_part_0070 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (Class.cv (alphaDummy000 A)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0070 (A : Class) :
    (alphaDummy000 A) ∈ (((synCsn (Class.cv (alphaDummy000 A)))).fv ∪
      ((synCsn (Class.cv (alphaDummy000 A)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv (alphaDummy000 A)))).fv) (support_part_0070 A))

theorem support_part_0071 (t : Var) : t ∈ (((synCsn (Class.cv t))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0071 (t : Var) :
    t ∈ (((synCsn (Class.cv t))).fv ∪ ((synCsn (Class.cv t))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv t))).fv) (support_part_0071 t))

theorem support_part_0072 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A)))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0072 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))))).fv)
      := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv (alphaDummy000 A)))))).fv)
      (support_part_0072 A))

theorem support_part_0073 (u t : Var) :
    u ∈ (((synCcompl (synCsn (synCpr (Class.cv t) (Class.cv u))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0073 (u t : Var) :
    u ∈ (((synCcompl (synCsn (synCsn (Class.cv t))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv t)
      (Class.cv u))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv t))))).fv)
      (support_part_0073 u t))

theorem support_part_0074 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0074 (A : Class) :
    (alphaDummy001 A) ∈ (((synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A))))).fv ∪ ((synCsn (synCpr (Class.cv (alphaDummy000 A))
      (Class.cv (alphaDummy001 A))))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A))))).fv)
      (support_part_0074 A))

theorem support_part_0075 (u t : Var) : u ∈ (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0075 (u t : Var) :
    u ∈ (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv ∪ ((synCsn (synCpr (Class.cv t)
      (Class.cv u)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv t) (Class.cv u)))).fv)
      (support_part_0075 u t))

theorem support_part_0076 (A : Class) :
    (alphaDummy001 A) ∈ (((synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))).fv) :=
  by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0076 (A : Class) :
    (alphaDummy001 A) ∈ (((synCpr (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))).fv) :=
  by
  exact (support_part_0076 A)

theorem support_part_0077 (u t : Var) : u ∈ (((synCpr (Class.cv t) (Class.cv u))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0077 (u t : Var) : u ∈ (((synCpr (Class.cv t) (Class.cv u))).fv) := by
  exact (support_part_0077 u t)

theorem support_part_0078 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0078 (A : Class) :
    (alphaDummy001 A) ∈ (((synCcompl (synCsn (Class.cv (alphaDummy000 A))))).fv ∪
      ((synCcompl (synCsn (Class.cv (alphaDummy001 A))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv (alphaDummy000 A))))).fv)
      (support_part_0078 A))

theorem support_part_0079 (u : Var) : u ∈ (((synCcompl (synCsn (Class.cv u)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0079 (u t : Var) :
    u ∈ (((synCcompl (synCsn (Class.cv t)))).fv ∪ ((synCcompl (synCsn (Class.cv u)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv t)))).fv) (support_part_0079 u))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def splitAlpha0000 (x y z : Var) (A : Class) (dv_y_z : y ≠ z) :
    TAlphaWff [((alphaDummy018 A), (alphaDummy019 y z)), ((alphaDummy016 A), (alphaDummy017 y z)),
      ((alphaDummy014 A), (alphaDummy015 y z)), ((alphaDummy006 A), (alphaDummy007 y z)),
      ((alphaDummy005 A), z), ((alphaDummy004 A), y), ((alphaDummy003 A), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy018 A))
      (synCcompl (synCsn (Class.cv (alphaDummy004 A)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy018 A))
      (synCcompl (synCsn (Class.cv (alphaDummy005 A)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy019 y z)) (synCcompl (synCsn (Class.cv y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy019 y z)) (synCcompl (synCsn (Class.cv z)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0014 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0012 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0010 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0008 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_y_z (TAlphaVar.here _ _ _)) <|
  TAlphaWff.neg <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0026 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0024 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0022 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0020 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0018 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0016 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 y z) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def splitAlpha0001 (x y z v u t : Var) (A : Class) (dv_u_v : u ≠ v) :
    TAlphaWff [((alphaDummy042 A), (alphaDummy043 v u)), ((alphaDummy040 A), (alphaDummy041 v u)),
      ((alphaDummy038 A), (alphaDummy039 v u)), ((alphaDummy030 A), (alphaDummy031 v u)),
      ((alphaDummy002 A), v), ((alphaDummy001 A), u), ((alphaDummy000 A), t), ((alphaDummy005 A),
      z), ((alphaDummy004 A), y), ((alphaDummy003 A), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy042 A))
      (synCcompl (synCsn (Class.cv (alphaDummy001 A)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy042 A))
      (synCcompl (synCsn (Class.cv (alphaDummy002 A)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy043 v u)) (synCcompl (synCsn (Class.cv u))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy043 v u)) (synCcompl (synCsn (Class.cv v)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 u) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0046 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0047 u) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0044 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0045 v u) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0042 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0043 v u) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0040 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 v u) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 v u) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_u_v (TAlphaVar.here _ _ _)) <|
  TAlphaWff.neg <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0058 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0059 v) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0056 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0057 v) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0054 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0055 v u) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0052 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0053 v u) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0050 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 v u) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0048 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0049 v u) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def splitAlpha0002 (x y z v u t : Var) (A : Class) (dv_t_u : t ≠ u) (dv_t_v : t ≠ v)
    (dv_u_v : u ≠ v) :
    TAlphaWff [((alphaDummy058 A), (alphaDummy059 u t)), ((alphaDummy056 A), (alphaDummy057 u t)),
      ((alphaDummy054 A), (alphaDummy055 u t)), ((alphaDummy050 A), (alphaDummy051 u t)),
      ((alphaDummy002 A), v), ((alphaDummy001 A), u), ((alphaDummy000 A), t), ((alphaDummy005 A),
      z), ((alphaDummy004 A), y), ((alphaDummy003 A), x)]
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy058 A))
      (synCcompl (synCsn (Class.cv (alphaDummy000 A)))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy058 A))
      (synCcompl (synCsn (Class.cv (alphaDummy001 A)))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy059 u t)) (synCcompl (synCsn (Class.cv t))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy059 u t)) (synCcompl (synCsn (Class.cv u)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 t) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0070 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0071 t) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0068 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0069 u t) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0066 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0067 u t) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0064 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0065 u t) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0060 A) 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0061 u t) 0)) <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_t_v <|
      TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_t_u (TAlphaVar.here _ _ _)) <|
  TAlphaWff.neg <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 u) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0046 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0047 u) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0078 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0079 u t) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0076 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0077 u t) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0074 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0075 u t) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0072 A) 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0073 u t) 0)) <|
  TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_u_v (TAlphaVar.here _ _ _)

/-- Alpha certificate `splitAlpha0003` used by `nominalDfIns3k`. -/
@[expose]
noncomputable def splitAlpha0003 (x y z v u t : Var) (A : Class) (dv_A_t : t ∉ A.fv)
    (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv) (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv)
    (dv_A_z : z ∉ A.fv) (dv_t_u : t ≠ u) (dv_t_v : t ≠ v) (dv_t_y : t ≠ y) (dv_t_z : t ≠ z)
    (dv_u_v : u ≠ v) (dv_u_y : u ≠ y) (dv_u_z : u ≠ z) (dv_v_y : v ≠ y) (dv_v_z : v ≠ z)
    (dv_y_z : y ≠ z) :
    TAlphaWff [((alphaDummy002 A), v), ((alphaDummy001 A), u), ((alphaDummy000 A), t),
      ((alphaDummy005 A), z), ((alphaDummy004 A), y), ((alphaDummy003 A), x)]
      (Wff.imp (synWa (Wff.classEq (Class.cv (alphaDummy004 A))
      (synCsn (synCsn (Class.cv (alphaDummy000 A))))) (Wff.classEq (Class.cv (alphaDummy005 A))
      (synCopk (Class.cv (alphaDummy001 A)) (Class.cv (alphaDummy002 A)))))
      (Wff.neg (Wff.classMem (synCopk (Class.cv (alphaDummy000 A)) (Class.cv (alphaDummy001 A)))
      A))) (Wff.imp (synWa (Wff.classEq (Class.cv y) (synCsn (synCsn (Class.cv t))))
      (Wff.classEq (Class.cv z) (synCopk (Class.cv u) (Class.cv v))))
      (Wff.neg (Wff.classMem (synCopk (Class.cv t) (Class.cv u)) A))) :=
  TAlphaWff.imp
    (TAlphaWff.conj
        (TAlphaWff.classEq
            (TAlphaClass.cv <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_v_y) <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_u_y) <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_t_y) <|
              TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_y_z <|
              TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 t) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 t) 0)) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_t_v <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_t_u <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classEq
        (TAlphaClass.cv <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_v_z) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_u_z) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) (Ne.symm dv_t_z) <|
          TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0038 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 u) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0036 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0037 u) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0034 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0035 u) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0032 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0033 v u) 0)) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_u_v <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0001 x y z v u t A dv_u_v))) <| TAlphaWff.neg <|
  TAlphaWff.classMem
    (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
        (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
          TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0030 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0031 t) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0028 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0029 t) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0062 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0063 t) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0060 A) 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0061 u t) 0)) <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_t_v <|
          TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_t_u <|
          TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
      TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg (TAlphaWff.neg (splitAlpha0002 x y z v u t A dv_t_u dv_t_v dv_u_v))) <|
  TAlphaClass.reflOfFvFresh _ _
    (TEnvFresh.cons (fresh_058 A) dv_A_v (TEnvFresh.cons (fresh_057 A) dv_A_u (TEnvFresh.cons
        (fresh_056 A) dv_A_t (TEnvFresh.cons (fresh_061 A) dv_A_z (TEnvFresh.cons (fresh_060 A)
        dv_A_y (TEnvFresh.cons (fresh_059 A) dv_A_x ((by simp [TEnvFresh]))))))))

end Ins3kAlpha

open Ins3kAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_ins3k`. -/
@[expose]
noncomputable def nominalDfIns3k (x : Var) (y : Var) (z : Var) (v : Var) (u : Var)
    (t : Var) (A : Class) (dv_A_t : t ∉ A.fv) (dv_A_u : u ∉ A.fv) (dv_A_v : v ∉ A.fv)
    (dv_A_x : x ∉ A.fv) (dv_A_y : y ∉ A.fv) (dv_A_z : z ∉ A.fv) (dv_t_u : t ≠ u)
    (dv_t_v : t ≠ v) (_dv_t_x : t ≠ x) (dv_t_y : t ≠ y) (dv_t_z : t ≠ z) (dv_u_v : u ≠ v)
    (_dv_u_x : u ≠ x) (dv_u_y : u ≠ y) (dv_u_z : u ≠ z) (_dv_v_x : v ≠ x) (dv_v_y : v ≠ y)
    (dv_v_z : v ≠ z) (dv_x_y : x ≠ y) (dv_x_z : x ≠ z) (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.classEq (synCins3k A) (.cab x (synWex y (synWex z
              (synWa (.classEq (.cv x) (synCopk (.cv y) (.cv z))) (synWex t (synWex u
                    (synWex v (synW3a (.classEq (.cv y) (synCsn (synCsn (.cv t))))
                        (.classEq (.cv z) (synCopk (.cv u) (.cv v)))
                        (.classMem (synCopk (.cv t) (.cv u)) A)))))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classEq
          (TAlphaClass.cv <| TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_z <|
            TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_x_y <|
            TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0006 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0004 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0002 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0000 A) 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
            TAlphaVar.there (freshVar_injective ((A).fv) (by decide)) dv_y_z <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x y z A dv_y_z))) <| TAlphaWff.ex <|
    TAlphaWff.ex <| TAlphaWff.ex <|
    TAlphaWff.neg
      (splitAlpha0003 x y z v u t A dv_A_t dv_A_u dv_A_v dv_A_x dv_A_y dv_A_z dv_t_u dv_t_v dv_t_y
          dv_t_z dv_u_v dv_u_y dv_u_z dv_v_y dv_v_z dv_y_z)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
