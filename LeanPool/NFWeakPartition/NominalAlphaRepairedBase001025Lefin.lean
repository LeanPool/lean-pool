/-
Copyright (c) 2026 Elliot Glazer and NFNotWPP contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and NFNotWPP contributors
-/

module

public import LeanPool.NFWeakPartition.NominalAlphaTransport
public import LeanPool.NFWeakPartition.WPPCompactSyntaxFVExplicitPart010
public import LeanPool.NFWeakPartition.FocusedFVPaths

/-! NF weak partition development: NominalAlphaRepairedBase001025Lefin. -/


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

/-! Shared variables, support facts, and alpha certificates for `nominalDfLefin`. -/


namespace LefinAlpha

/-- Bound variable `alphaDummy000` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy000 : Var :=
  (freshVar ((∅ : Finset Var)) 0)

/-- Bound variable `alphaDummy001` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy001 : Var :=
  (freshVar ((∅ : Finset Var)) 1)

/-- Bound variable `alphaDummy002` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy002 : Var :=
  (freshVar ((∅ : Finset Var)) 2)

/-- Bound variable `alphaDummy003` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy003 : Var :=
  (freshVar ((∅ : Finset Var)) 3)

/-- Bound variable `alphaDummy004` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy004 : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv alphaDummy002))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))))).fv) 0)

/-- Bound variable `alphaDummy005` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy005 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪
    ((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv) 0)

/-- Bound variable `alphaDummy006` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy006 : Var :=
  (freshVar (((synCsn (synCsn (Class.cv alphaDummy002)))).fv ∪
    ((synCsn (synCsn (Class.cv alphaDummy002)))).fv) 0)

/-- Bound variable `alphaDummy007` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy007 (y : Var) : Var :=
  (freshVar (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) 0)

/-- Bound variable `alphaDummy008` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy008 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy002))).fv) 0)

/-- Bound variable `alphaDummy009` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy009 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy010` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy010 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv) 0)

/-- Bound variable `alphaDummy011` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy011 (y : Var) : Var :=
  (freshVar (((Class.cv y)).fv) 0)

/-- Bound variable `alphaDummy012` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy012 : Var :=
  (freshVar (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv ∪
    ((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv) 0)

/-- Bound variable `alphaDummy013` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy013 (y z : Var) : Var :=
  (freshVar (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
    (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy014` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy014 : Var :=
  (freshVar (((synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))).fv) 0)

/-- Bound variable `alphaDummy015` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy015 (y z : Var) : Var :=
  (freshVar (((synCpr (Class.cv y) (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy016` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy016 : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv ∪
    ((synCcompl (synCsn (Class.cv alphaDummy003)))).fv) 0)

/-- Bound variable `alphaDummy017` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy017 (y z : Var) : Var :=
  (freshVar (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) 0)

/-- Bound variable `alphaDummy018` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy018 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy002))).fv ∪ ((synCsn (Class.cv alphaDummy002))).fv) 0)

/-- Bound variable `alphaDummy019` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy019 (y : Var) : Var :=
  (freshVar (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) 0)

/-- Bound variable `alphaDummy020` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy020 : Var :=
  (freshVar (((synCsn (Class.cv alphaDummy003))).fv ∪ ((synCsn (Class.cv alphaDummy003))).fv) 0)

/-- Bound variable `alphaDummy021` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy021 (z : Var) : Var :=
  (freshVar (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) 0)

/-- Bound variable `alphaDummy022` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy022 : Var :=
  (freshVar (((Class.cv alphaDummy003)).fv) 0)

/-- Bound variable `alphaDummy023` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy023 (z : Var) : Var :=
  (freshVar (((Class.cv z)).fv) 0)

/-- Bound variable `alphaDummy024` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy024 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 0)

/-- Bound variable `alphaDummy025` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy025 : Var :=
  (freshVar (((Class.cab alphaDummy000 (synWa (Wff.classMem (synC0c) (Class.cv alphaDummy000))
    (synWral alphaDummy001 (Class.cv alphaDummy000) (Wff.classMem (synCplc (Class.cv alphaDummy001)
    (synC1c)) (Class.cv alphaDummy000)))))).fv) 1)

/-- Bound variable `alphaDummy026` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy026 : Var :=
  (freshVar (((synC0)).fv) 0)

/-- Bound variable `alphaDummy027` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy027 : Var :=
  (freshVar (((synCnin (synCvv) (synCcompl (synCvv)))).fv ∪ ((synCnin (synCvv)
    (synCcompl (synCvv)))).fv) 0)

/-- Bound variable `alphaDummy028` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy028 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCcompl (synCvv))).fv) 0)

/-- Bound variable `alphaDummy029` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy029 : Var :=
  (freshVar (((synCvv)).fv ∪ ((synCvv)).fv) 0)

/-- Bound variable `alphaDummy030` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy030 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 0)

/-- Bound variable `alphaDummy031` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy031 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 1)

/-- Bound variable `alphaDummy032` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy032 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) 2)

/-- Bound variable `alphaDummy033` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy033 : Var :=
  (freshVar (((Class.cv alphaDummy001)).fv) 0)

/-- Bound variable `alphaDummy034` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy034 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv ∪
    ((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) 0)

/-- Bound variable `alphaDummy035` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy035 : Var :=
  (freshVar (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy032)).fv) 0)

/-- Bound variable `alphaDummy036` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy036 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy031))).fv ∪ ((synCcompl (Class.cv alphaDummy032))).fv)
    0)

/-- Bound variable `alphaDummy037` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy037 : Var :=
  (freshVar (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy031)).fv) 0)

/-- Bound variable `alphaDummy038` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy038 : Var :=
  (freshVar (((Class.cv alphaDummy032)).fv ∪ ((Class.cv alphaDummy032)).fv) 0)

/-- Bound variable `alphaDummy039` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy039 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) 0)

/-- Bound variable `alphaDummy040` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy040 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) 1)

/-- Bound variable `alphaDummy041` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy041 : Var :=
  (freshVar (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) 2)

/-- Bound variable `alphaDummy042` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy042 (y w : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv w)).fv) 0)

/-- Bound variable `alphaDummy043` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy043 (y w : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv w)).fv) 1)

/-- Bound variable `alphaDummy044` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy044 (y w : Var) : Var :=
  (freshVar (((Class.cv y)).fv ∪ ((Class.cv w)).fv) 2)

/-- Bound variable `alphaDummy045` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy045 : Var :=
  (freshVar (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv ∪
    ((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv) 0)

/-- Bound variable `alphaDummy046` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy046 (y w : Var) : Var :=
  (freshVar (((synCnin (Class.cv (alphaDummy043 y w)) (Class.cv (alphaDummy044 y w)))).fv ∪
    ((synCnin (Class.cv (alphaDummy043 y w)) (Class.cv (alphaDummy044 y w)))).fv) 0)

/-- Bound variable `alphaDummy047` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy047 : Var :=
  (freshVar (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy041)).fv) 0)

/-- Bound variable `alphaDummy048` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy048 (y w : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy043 y w))).fv ∪ ((Class.cv (alphaDummy044 y w))).fv) 0)

/-- Bound variable `alphaDummy049` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy049 : Var :=
  (freshVar (((synCcompl (Class.cv alphaDummy040))).fv ∪ ((synCcompl (Class.cv alphaDummy041))).fv)
    0)

/-- Bound variable `alphaDummy050` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy050 (y w : Var) : Var :=
  (freshVar (((synCcompl (Class.cv (alphaDummy043 y w)))).fv ∪
    ((synCcompl (Class.cv (alphaDummy044 y w)))).fv) 0)

/-- Bound variable `alphaDummy051` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy051 : Var :=
  (freshVar (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy040)).fv) 0)

/-- Bound variable `alphaDummy052` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy052 (y w : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy043 y w))).fv ∪ ((Class.cv (alphaDummy043 y w))).fv) 0)

/-- Bound variable `alphaDummy053` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy053 : Var :=
  (freshVar (((Class.cv alphaDummy041)).fv ∪ ((Class.cv alphaDummy041)).fv) 0)

/-- Bound variable `alphaDummy054` used by `nominalDfLefin`. -/
@[expose]
noncomputable def alphaDummy054 (y w : Var) : Var :=
  (freshVar (((Class.cv (alphaDummy044 y w))).fv ∪ ((Class.cv (alphaDummy044 y w))).fv) 0)

theorem support_part_0000 :
    alphaDummy002 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy002))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0000 :
    alphaDummy002 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy002))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn
            (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))))).fv)
      support_part_0000)

theorem support_part_0001 (y : Var) : y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0001 (y z : Var) :
    y ∈ (((synCcompl (synCsn (synCsn (Class.cv y))))).fv ∪ ((synCcompl (synCsn (synCpr (Class.cv y)
      (Class.cv z))))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (synCpr (Class.cv y) (Class.cv z))))).fv)
      (support_part_0001 y))

theorem support_part_0002 : alphaDummy002 ∈ (((synCsn (synCsn (Class.cv alphaDummy002)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0002 :
    alphaDummy002 ∈ (((synCsn (synCsn (Class.cv alphaDummy002)))).fv ∪
      ((synCsn (synCsn (Class.cv alphaDummy002)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv alphaDummy002)))).fv)
      support_part_0002)

theorem support_part_0003 (y : Var) : y ∈ (((synCsn (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0003 (y : Var) :
    y ∈ (((synCsn (synCsn (Class.cv y)))).fv ∪ ((synCsn (synCsn (Class.cv y)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCsn (Class.cv y)))).fv) (support_part_0003 y))

theorem support_part_0004 : alphaDummy002 ∈ (((synCsn (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0004 : alphaDummy002 ∈ (((synCsn (Class.cv alphaDummy002))).fv) := by
  exact support_part_0004

theorem support_part_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0005 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  exact (support_part_0005 y)

theorem support_part_0006 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0006 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  exact support_part_0006

theorem support_part_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0007 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  exact (support_part_0007 y)

theorem support_part_0008 :
    alphaDummy002 ∈ (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0008 :
    alphaDummy002 ∈ (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv ∪
      ((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv)
      support_part_0008)

theorem support_part_0009 (y z : Var) : y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, true_or]

theorem support_mem_0009 (y z : Var) :
    y ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0009 y z))

theorem support_part_0010 :
    alphaDummy002 ∈ (((synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0010 :
    alphaDummy002 ∈ (((synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))).fv) := by
  exact support_part_0010

theorem support_part_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    true_or]

theorem support_mem_0011 (y z : Var) : y ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0011 y z)

theorem support_part_0012 : alphaDummy002 ∈ (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0012 :
    alphaDummy002 ∈ (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv ∪
      ((synCcompl (synCsn (Class.cv alphaDummy003)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv alphaDummy003)))).fv)
      support_part_0012)

theorem support_part_0013 (y : Var) : y ∈ (((synCcompl (synCsn (Class.cv y)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0013 (y z : Var) :
    y ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (synCsn (Class.cv z)))).fv) (support_part_0013 y))

theorem support_part_0014 : alphaDummy002 ∈ (((synCsn (Class.cv alphaDummy002))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0014 :
    alphaDummy002 ∈ (((synCsn (Class.cv alphaDummy002))).fv ∪
      ((synCsn (Class.cv alphaDummy002))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv alphaDummy002))).fv) support_part_0014)

theorem support_part_0015 (y : Var) : y ∈ (((synCsn (Class.cv y))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0015 (y : Var) :
    y ∈ (((synCsn (Class.cv y))).fv ∪ ((synCsn (Class.cv y))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv y))).fv) (support_part_0015 y))

theorem support_part_0016 :
    alphaDummy003 ∈ (((synCcompl (synCsn (synCpr (Class.cv alphaDummy002)
      (Class.cv alphaDummy003))))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_ccompl,
    fv_syn_cpr, fv_syn_csn, eq_self, or_true]

theorem support_mem_0016 :
    alphaDummy003 ∈ (((synCcompl (synCsn (synCsn (Class.cv alphaDummy002))))).fv ∪
      ((synCcompl (synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (synCsn (Class.cv alphaDummy002))))).fv)
      support_part_0016)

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

theorem support_part_0018 :
    alphaDummy003 ∈ (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0018 :
    alphaDummy003 ∈ (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv ∪
      ((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCsn (synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003)))).fv)
      support_part_0018)

theorem support_part_0019 (y z : Var) : z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr,
    fv_syn_csn, eq_self, or_true]

theorem support_mem_0019 (y z : Var) :
    z ∈ (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv ∪ ((synCsn (synCpr (Class.cv y)
      (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (synCpr (Class.cv y) (Class.cv z)))).fv)
      (support_part_0019 y z))

theorem support_part_0020 :
    alphaDummy003 ∈ (((synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0020 :
    alphaDummy003 ∈ (((synCpr (Class.cv alphaDummy002) (Class.cv alphaDummy003))).fv) := by
  exact support_part_0020

theorem support_part_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cpr, eq_self,
    or_true]

theorem support_mem_0021 (y z : Var) : z ∈ (((synCpr (Class.cv y) (Class.cv z))).fv) := by
  exact (support_part_0021 y z)

theorem support_part_0022 : alphaDummy003 ∈ (((synCcompl (synCsn (Class.cv alphaDummy003)))).fv) :=
  by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0022 :
    alphaDummy003 ∈ (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv ∪
      ((synCcompl (synCsn (Class.cv alphaDummy003)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv alphaDummy002)))).fv)
      support_part_0022)

theorem support_part_0023 (z : Var) : z ∈ (((synCcompl (synCsn (Class.cv z)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, fv_syn_csn, eq_self]

theorem support_mem_0023 (y z : Var) :
    z ∈ (((synCcompl (synCsn (Class.cv y)))).fv ∪ ((synCcompl (synCsn (Class.cv z)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (synCsn (Class.cv y)))).fv) (support_part_0023 z))

theorem support_part_0024 : alphaDummy003 ∈ (((synCsn (Class.cv alphaDummy003))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0024 :
    alphaDummy003 ∈ (((synCsn (Class.cv alphaDummy003))).fv ∪
      ((synCsn (Class.cv alphaDummy003))).fv) := by
  exact
    (Finset.mem_union_left (((synCsn (Class.cv alphaDummy003))).fv) support_part_0024)

theorem support_part_0025 (z : Var) : z ∈ (((synCsn (Class.cv z))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_csn, eq_self]

theorem support_mem_0025 (z : Var) :
    z ∈ (((synCsn (Class.cv z))).fv ∪ ((synCsn (Class.cv z))).fv) := by
  exact (Finset.mem_union_left (((synCsn (Class.cv z))).fv) (support_part_0025 z))

theorem support_part_0026 : alphaDummy003 ∈ (((Class.cv alphaDummy003)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0026 : alphaDummy003 ∈ (((Class.cv alphaDummy003)).fv) := by
  exact support_part_0026

theorem support_part_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0027 (z : Var) : z ∈ (((Class.cv z)).fv) := by
  exact (support_part_0027 z)

theorem support_part_0028 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0028 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) := by
  exact (Finset.mem_union_left (((synC1c)).fv) support_part_0028)

theorem support_part_0029 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0029 : alphaDummy001 ∈ (((Class.cv alphaDummy001)).fv) := by
  exact support_part_0029

theorem support_part_0030 :
    alphaDummy031 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0030 :
    alphaDummy031 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv ∪
      ((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv)
      support_part_0030)

theorem support_part_0031 : alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0031 :
    alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy032)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy032)).fv) support_part_0031)

theorem support_part_0032 :
    alphaDummy032 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0032 :
    alphaDummy032 ∈ (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv ∪
      ((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy031) (Class.cv alphaDummy032))).fv)
      support_part_0032)

theorem support_part_0033 : alphaDummy032 ∈ (((Class.cv alphaDummy032)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0033 :
    alphaDummy032 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy032)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy031)).fv) support_part_0033)

theorem support_part_0034 : alphaDummy031 ∈ (((synCcompl (Class.cv alphaDummy031))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0034 :
    alphaDummy031 ∈ (((synCcompl (Class.cv alphaDummy031))).fv ∪
      ((synCcompl (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy032))).fv) support_part_0034)

theorem support_part_0035 : alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0035 :
    alphaDummy031 ∈ (((Class.cv alphaDummy031)).fv ∪ ((Class.cv alphaDummy031)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy031)).fv) support_part_0035)

theorem support_part_0036 : alphaDummy032 ∈ (((synCcompl (Class.cv alphaDummy032))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0036 :
    alphaDummy032 ∈ (((synCcompl (Class.cv alphaDummy031))).fv ∪
      ((synCcompl (Class.cv alphaDummy032))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy031))).fv) support_part_0036)

theorem support_part_0037 : alphaDummy032 ∈ (((Class.cv alphaDummy032)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0037 :
    alphaDummy032 ∈ (((Class.cv alphaDummy032)).fv ∪ ((Class.cv alphaDummy032)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy032)).fv) support_part_0037)

theorem support_part_0038 : alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0038 :
    alphaDummy002 ∈ (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy000)).fv) support_part_0038)

theorem support_part_0039 (y : Var) : y ∈ (((Class.cv y)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0039 (y w : Var) : y ∈ (((Class.cv y)).fv ∪ ((Class.cv w)).fv) := by
  exact (Finset.mem_union_left (((Class.cv w)).fv) (support_part_0039 y))

theorem support_part_0040 : alphaDummy000 ∈ (((Class.cv alphaDummy000)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0040 :
    alphaDummy000 ∈ (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy002)).fv) support_part_0040)

theorem support_part_0041 (w : Var) : w ∈ (((Class.cv w)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0041 (y w : Var) : w ∈ (((Class.cv y)).fv ∪ ((Class.cv w)).fv) := by
  exact (Finset.mem_union_right (((Class.cv y)).fv) (support_part_0041 w))

theorem support_part_0042 :
    alphaDummy040 ∈ (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0042 :
    alphaDummy040 ∈ (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv ∪
      ((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv)
      support_part_0042)

theorem support_part_0043 (y w : Var) :
    (alphaDummy043 y w) ∈ (((synCnin (Class.cv (alphaDummy043 y w))
      (Class.cv (alphaDummy044 y w)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    true_or]

theorem support_mem_0043 (y w : Var) :
    (alphaDummy043 y w) ∈ (((synCnin (Class.cv (alphaDummy043 y w))
      (Class.cv (alphaDummy044 y w)))).fv ∪ ((synCnin (Class.cv (alphaDummy043 y w))
      (Class.cv (alphaDummy044 y w)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy043 y w)) (Class.cv (alphaDummy044 y w)))).fv)
      (support_part_0043 y w))

theorem support_part_0044 : alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0044 :
    alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy041)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy041)).fv) support_part_0044)

theorem support_part_0045 (y w : Var) :
    (alphaDummy043 y w) ∈ (((Class.cv (alphaDummy043 y w))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0045 (y w : Var) :
    (alphaDummy043 y w) ∈ (((Class.cv (alphaDummy043 y w))).fv ∪
      ((Class.cv (alphaDummy044 y w))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy044 y w))).fv) (support_part_0045 y w))

theorem support_part_0046 :
    alphaDummy041 ∈ (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0046 :
    alphaDummy041 ∈ (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv ∪
      ((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv alphaDummy040) (Class.cv alphaDummy041))).fv)
      support_part_0046)

theorem support_part_0047 (y w : Var) :
    (alphaDummy044 y w) ∈ (((synCnin (Class.cv (alphaDummy043 y w))
      (Class.cv (alphaDummy044 y w)))).fv) := by
  simp only [Finset.mem_singleton, Finset.mem_union, fv_class_cv, fv_syn_cnin, eq_self,
    or_true]

theorem support_mem_0047 (y w : Var) :
    (alphaDummy044 y w) ∈ (((synCnin (Class.cv (alphaDummy043 y w))
      (Class.cv (alphaDummy044 y w)))).fv ∪ ((synCnin (Class.cv (alphaDummy043 y w))
      (Class.cv (alphaDummy044 y w)))).fv) := by
  exact
    (Finset.mem_union_left
      (((synCnin (Class.cv (alphaDummy043 y w)) (Class.cv (alphaDummy044 y w)))).fv)
      (support_part_0047 y w))

theorem support_part_0048 : alphaDummy041 ∈ (((Class.cv alphaDummy041)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0048 :
    alphaDummy041 ∈ (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy041)).fv) := by
  exact (Finset.mem_union_right (((Class.cv alphaDummy040)).fv) support_part_0048)

theorem support_part_0049 (y w : Var) :
    (alphaDummy044 y w) ∈ (((Class.cv (alphaDummy044 y w))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0049 (y w : Var) :
    (alphaDummy044 y w) ∈ (((Class.cv (alphaDummy043 y w))).fv ∪
      ((Class.cv (alphaDummy044 y w))).fv) := by
  exact (Finset.mem_union_right (((Class.cv (alphaDummy043 y w))).fv) (support_part_0049 y w))

theorem support_part_0050 : alphaDummy040 ∈ (((synCcompl (Class.cv alphaDummy040))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0050 :
    alphaDummy040 ∈ (((synCcompl (Class.cv alphaDummy040))).fv ∪
      ((synCcompl (Class.cv alphaDummy041))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv alphaDummy041))).fv) support_part_0050)

theorem support_part_0051 (y w : Var) :
    (alphaDummy043 y w) ∈ (((synCcompl (Class.cv (alphaDummy043 y w)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0051 (y w : Var) :
    (alphaDummy043 y w) ∈ (((synCcompl (Class.cv (alphaDummy043 y w)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy044 y w)))).fv) := by
  exact
    (Finset.mem_union_left (((synCcompl (Class.cv (alphaDummy044 y w)))).fv) (support_part_0051 y
        w))

theorem support_part_0052 : alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0052 :
    alphaDummy040 ∈ (((Class.cv alphaDummy040)).fv ∪ ((Class.cv alphaDummy040)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy040)).fv) support_part_0052)

theorem support_part_0053 (y w : Var) :
    (alphaDummy043 y w) ∈ (((Class.cv (alphaDummy043 y w))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0053 (y w : Var) :
    (alphaDummy043 y w) ∈ (((Class.cv (alphaDummy043 y w))).fv ∪
      ((Class.cv (alphaDummy043 y w))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy043 y w))).fv) (support_part_0053 y w))

theorem support_part_0054 : alphaDummy041 ∈ (((synCcompl (Class.cv alphaDummy041))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0054 :
    alphaDummy041 ∈ (((synCcompl (Class.cv alphaDummy040))).fv ∪
      ((synCcompl (Class.cv alphaDummy041))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv alphaDummy040))).fv) support_part_0054)

theorem support_part_0055 (y w : Var) :
    (alphaDummy044 y w) ∈ (((synCcompl (Class.cv (alphaDummy044 y w)))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, fv_syn_ccompl, eq_self]

theorem support_mem_0055 (y w : Var) :
    (alphaDummy044 y w) ∈ (((synCcompl (Class.cv (alphaDummy043 y w)))).fv ∪
      ((synCcompl (Class.cv (alphaDummy044 y w)))).fv) := by
  exact
    (Finset.mem_union_right (((synCcompl (Class.cv (alphaDummy043 y w)))).fv) (support_part_0055 y
        w))

theorem support_part_0056 : alphaDummy041 ∈ (((Class.cv alphaDummy041)).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0056 :
    alphaDummy041 ∈ (((Class.cv alphaDummy041)).fv ∪ ((Class.cv alphaDummy041)).fv) := by
  exact (Finset.mem_union_left (((Class.cv alphaDummy041)).fv) support_part_0056)

theorem support_part_0057 (y w : Var) :
    (alphaDummy044 y w) ∈ (((Class.cv (alphaDummy044 y w))).fv) := by
  simp only [Finset.mem_singleton, fv_class_cv, eq_self]

theorem support_mem_0057 (y w : Var) :
    (alphaDummy044 y w) ∈ (((Class.cv (alphaDummy044 y w))).fv ∪
      ((Class.cv (alphaDummy044 y w))).fv) := by
  exact (Finset.mem_union_left (((Class.cv (alphaDummy044 y w))).fv) (support_part_0057 y w))

/-- Alpha certificate `splitAlpha0000` used by `nominalDfLefin`. -/
@[expose]
noncomputable def splitAlpha0000 (x y z : Var) (dv_y_z : y ≠ z) :
    TAlphaWff [(alphaDummy016, (alphaDummy017 y z)), (alphaDummy014, (alphaDummy015 y z)),
      (alphaDummy012, (alphaDummy013 y z)), (alphaDummy004, (alphaDummy005 y z)),
      (alphaDummy003, z), (alphaDummy002, y), (alphaDummy001, x)]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy016) (synCcompl (synCsn (Class.cv alphaDummy002))))
      (Wff.neg (Wff.classMem (Class.cv alphaDummy016)
      (synCcompl (synCsn (Class.cv alphaDummy003))))))
      (Wff.imp (Wff.classMem (Class.cv (alphaDummy017 y z)) (synCcompl (synCsn (Class.cv y))))
      (Wff.neg (Wff.classMem (Class.cv (alphaDummy017 y z)) (synCcompl (synCsn (Class.cv z)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0014 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0015 y) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0012 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0013 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0010 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0011 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0008 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0009 y z) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
      TAlphaVar.here _ _ _) <| TAlphaWff.neg <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <| TAlphaWff.neg <|
  TAlphaWff.conjSelf <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0026 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0027 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0024 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0025 z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0022 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0023 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0020 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0021 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0018 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0019 y z) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0016 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0017 y z) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0001` used by `nominalDfLefin`. -/
@[expose]
noncomputable def splitAlpha0001 (x y z w : Var) :
    TAlphaWff [(alphaDummy032, alphaDummy032), (alphaDummy031, alphaDummy031),
      (alphaDummy030, alphaDummy030), (alphaDummy001, alphaDummy001),
      (alphaDummy000, alphaDummy000), (alphaDummy025, alphaDummy025),
      (alphaDummy024, alphaDummy024), (alphaDummy000, w), (alphaDummy003, z), (alphaDummy002, y),
      (alphaDummy001, x)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy031)
      (Class.cv alphaDummy032)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy030)
      (synCun (Class.cv alphaDummy031) (Class.cv alphaDummy032)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy031) (Class.cv alphaDummy032)) (synC0))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy030) (synCun (Class.cv alphaDummy031)
      (Class.cv alphaDummy032))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0031 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0031 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0))
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0030 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
                (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0033 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0033 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0))
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0032 0)) <| TAlphaVar.here _ _ _) <|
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
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0035 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0035 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0034 0))
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0034 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide))
        (freshVar_injective (((Class.cv alphaDummy001)).fv ∪ ((synC1c)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0037 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0037 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0036 0))
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0036 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0002` used by `nominalDfLefin`. -/
@[expose]
noncomputable def splitAlpha0002 (x y z w : Var) :
    TAlphaWff [(alphaDummy041, (alphaDummy044 y w)), (alphaDummy040, (alphaDummy043 y w)),
      (alphaDummy039, (alphaDummy042 y w)), (alphaDummy000, w), (alphaDummy003, z),
      (alphaDummy002, y), (alphaDummy001, x)] (Wff.imp (Wff.classEq (synCin (Class.cv alphaDummy040)
      (Class.cv alphaDummy041)) (synC0)) (Wff.neg (Wff.classEq (Class.cv alphaDummy039)
      (synCun (Class.cv alphaDummy040) (Class.cv alphaDummy041)))))
      (Wff.imp (Wff.classEq (synCin (Class.cv (alphaDummy043 y w)) (Class.cv (alphaDummy044 y w)))
      (synC0)) (Wff.neg (Wff.classEq (Class.cv (alphaDummy042 y w))
      (synCun (Class.cv (alphaDummy043 y w)) (Class.cv (alphaDummy044 y w)))))) :=
  TAlphaWff.imp
    (TAlphaWff.classEq
        (TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
          TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
          TAlphaWff.neg <| TAlphaWff.conj
            (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
              TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0044 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0045 y w) 0)) <| TAlphaVar.there
                (Nat.ne_of_lt (mem_lt_freshVar support_mem_0042 0))
                (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0043 y w) 0)) <| TAlphaVar.there
                (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv)
                    (by decide))
                (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv w)).fv) (by decide)) <|
              TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
          TAlphaClass.cv <| TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0048 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0049 y w) 0)) <| TAlphaVar.there
            (Nat.ne_of_lt (mem_lt_freshVar support_mem_0046 0))
            (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0047 y w) 0)) <| TAlphaVar.here _ _ _) <|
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
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) (by
            decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv w)).fv) (by decide)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) (by
            decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv w)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
      TAlphaWff.neg <| TAlphaWff.conjSelf <|
      TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
      TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0052 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0053 y w) 0)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0050 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0051 y w) 0)) <| TAlphaVar.there
        (freshVar_injective (((Class.cv alphaDummy002)).fv ∪ ((Class.cv alphaDummy000)).fv) (by
            decide))
        (freshVar_injective (((Class.cv y)).fv ∪ ((Class.cv w)).fv) (by decide)) <|
      TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
  TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
  TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0056 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0057 y w) 0)) <| TAlphaVar.there
    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0054 0))
    (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0055 y w) 0)) <| TAlphaVar.here _ _ _

/-- Alpha certificate `splitAlpha0003` used by `nominalDfLefin`. -/
@[expose]
noncomputable def splitAlpha0003 (x y z w : Var) (dv_w_y : w ≠ y) (dv_w_z : w ≠ z)
    (dv_y_z : y ≠ z) :
    TAlphaWff [(alphaDummy000, w), (alphaDummy003, z), (alphaDummy002, y), (alphaDummy001, x)]
      (Wff.imp (Wff.classMem (Class.cv alphaDummy000) (synCnnc))
      (Wff.neg (Wff.classEq (Class.cv alphaDummy003) (synCplc (Class.cv alphaDummy002)
      (Class.cv alphaDummy000))))) (Wff.imp (Wff.classMem (Class.cv w) (synCnnc))
      (Wff.neg (Wff.classEq (Class.cv z) (synCplc (Class.cv y) (Class.cv w))))) :=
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
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 1))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 1)) <| TAlphaVar.there
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0028 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.ex <| TAlphaWff.conj
                (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
                  TAlphaWff.ex <| TAlphaWff.classEq
                    (TAlphaClass.cv <| TAlphaVar.there
                        (freshVar_injective ((∅ : Finset Var)) (by decide))
                        (freshVar_injective ((∅ : Finset Var)) (by decide)) <|
                      TAlphaVar.here _ _ _) <| TAlphaClass.cab <|
                  TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
                  TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0029 0))
                    (Nat.ne_of_lt (mem_lt_freshVar support_mem_0029 0)) <| TAlphaVar.here _ _ _) <|
              TAlphaWff.neg (splitAlpha0001 x y z w)) <| TAlphaClass.cv <| TAlphaVar.there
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
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_w_z) <|
      TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0038 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 y w) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0038 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0039 y w) 0)) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) (Ne.symm dv_w_y) <|
      TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
      TAlphaVar.here _ _ _) <| TAlphaWff.ex <| TAlphaWff.conj
    (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0040 2))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 y w) 2)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0040 1))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 y w) 1)) <| TAlphaVar.there
        (Nat.ne_of_lt (mem_lt_freshVar support_mem_0040 0))
        (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0041 y w) 0)) <| TAlphaVar.here _ _ _) <|
  TAlphaWff.neg (splitAlpha0002 x y z w)

end LefinAlpha

open LefinAlpha

/-- Checked nominal proof certificate identified upstream as `nominal_df_lefin`. -/
@[expose]
noncomputable def nominalDfLefin (x : Var) (y : Var) (z : Var) (w : Var)
    (__dv_w_x : w ≠ x) (dv_w_y : w ≠ y) (dv_w_z : w ≠ z) (dv_x_y : x ≠ y) (dv_x_z : x ≠ z)
    (dv_y_z : y ≠ z) :
    Nominal.NPrf
      (.classEq (synClefin) (.cab x (synWex y (synWex z
              (synWa (.classEq (.cv x) (synCopk (.cv y) (.cv z))) (synWrex w (synCnnc)
                  (.classEq (.cv z) (synCplc (.cv y) (.cv w))))))))) :=
  by
  exact Nominal.alphaClassEq <| TAlphaClass.cab <| TAlphaWff.ex <| TAlphaWff.ex <| TAlphaWff.conj
      (TAlphaWff.classEq
          (TAlphaClass.cv <|
            TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_z <|
            TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_x_y <|
            TAlphaVar.here _ _ _) <| TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conj
          (TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.neg <| TAlphaWff.conjSelf <|
            TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
            TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cv <|
            TAlphaVar.there (Nat.ne_of_lt (mem_lt_freshVar support_mem_0006 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0007 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar support_mem_0004 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0005 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar support_mem_0002 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0003 y) 0)) <| TAlphaVar.there
              (Nat.ne_of_lt (mem_lt_freshVar support_mem_0000 0))
              (Nat.ne_of_lt (mem_lt_freshVar (support_mem_0001 y z) 0)) <|
            TAlphaVar.there (freshVar_injective ((∅ : Finset Var)) (by decide)) dv_y_z <|
            TAlphaVar.here _ _ _) <| TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <|
        TAlphaClass.cab <| TAlphaWff.neg <| TAlphaWff.conjSelf <|
        TAlphaWff.classMem (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.classEq (TAlphaClass.cv (TAlphaVar.here _ _ _)) <| TAlphaClass.cab <|
        TAlphaWff.neg (TAlphaWff.neg (splitAlpha0000 x y z dv_y_z))) <| TAlphaWff.ex <|
    TAlphaWff.neg (splitAlpha0003 x y z w dv_w_y dv_w_z dv_y_z)

end NFChoice.DirectNominalPrf.NominalAlphaWrappersRepaired
